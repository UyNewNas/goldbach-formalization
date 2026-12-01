import ImbalancedChen.P1OriginalFourthQ80SparseLookup
import ImbalancedChen.P1OriginalFourthRowQ80PrefixLeaves
import ImbalancedChen.P1OriginalFourthManifestSegments
import ImbalancedChen.P1OriginalFourthQ80PairedCorners

/-!
The checked sparse lookup is reused by all rows in this byte-bound block.
-/
namespace ImbalancedChen.P1OriginalFourthQ80PrefixBlocks

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthManifestSegments (archiveBlockBytes decode_archiveBlock)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow encodeRows decodeWireRows_encodeRows)
open P1OriginalFourthRowQ80Integer (rowMeshIndex)
open P1OriginalFourthRowQ80PrefixLeaves (packedRowUnitsInt)
open P1OriginalFourthQ80SparseLookup (checkSparse rowUnitsInt_sparse_eq sparseLookup)
open P1OriginalFourthQ80PairedCorners (rowUnitsIntPaired_eq)

private def requests : List (ℕ × ℕ) := [
  (5632, 142349901322925189184556), (5671, 139908226305197310407630), (5777, 133439356968643539712291), (5790, 132662620190354824721711),
  (5855, 128832484605973633021518), (5884, 127152168669615045999166), (5913, 125489251692169240901861), (5948, 123505260595673913896567),
  (5990, 121157330762960758584141), (6003, 120437796983750870475705), (6029, 119008875558441631451749), (6032, 118844867272982593665327),
  (6048, 117973174700939894656225), (6081, 116191289044487382589641), (6106, 114855611443560079995205), (6110, 114643035624129129274300),
  (6154, 112325189567075707399056), (6174, 111283965557112362048342), (6183, 110817915224287968593273), (6188, 110559666984832220026693),
  (6202, 109839106367829493993293), (6233, 108256812423156114257702), (6263, 106742805561926931220056), (6266, 106592332580416590436614),
  (6271, 106341917858145829910069), (6291, 105344917265363355795341), (6305, 104651436409736932906730), (6312, 104306055949619708076646),
  (6315, 104158312714074495313766), (6341, 102884810428839137450231), (6376, 101190019416160953232694), (6400, 100040740134308953635778),
  (6408, 99659959036689539509788), (6420, 99090946604319302845871), (6457, 97352722152250721011928), (6461, 97166267436718040051471),
  (6468, 96840654997958660044398), (6471, 96701372713285334509656), (6499, 95409072942484037675774), (6519, 94494445353163636661682),
  (6525, 94221422784894745665150), (6538, 93632028993026903675543), (6547, 93225710546725454290321), (6568, 92283097475995822297567),
  (6578, 91836913162146162138099), (6607, 90552702594946362210079), (6627, 89675423268679253326745), (6652, 88588386737911160444001),
  (6656, 88415442776377413124320), (6707, 86233988495361412433733), (6725, 85474439939019837923654), (6735, 85054792111353309497831),
  (6736, 85012918387452385023999), (6766, 83764378501361208531575), (6771, 83557727735650586759876), (6775, 83392702210841345781235),
  (6783, 83063436927754954106011), (6787, 82899196636651239278252), (6811, 81919231065680200094977), (6835, 80948611994329652796952),
  (6845, 80546932391042285640107), (6847, 80466789646872013537984), (6870, 79549762622486203223215), (6893, 78641192045597821690482),
  (6897, 78484039368820650427759), (6902, 78287955724255831201440), (6907, 78092268502805719963493), (6910, 77975046245012153917723),
  (6925, 77391069169450602079709), (6928, 77274699844176007658381), (6932, 77119761271137089259932), (6951, 76387237346914418497991),
  (6974, 75508060231627875173050), (6978, 75356002090849399575283), (6983, 75166279403004513755491), (6995, 74712528778707845197633),
  (7005, 74336107452711244722494), (7008, 74223482530969929172749), (7014, 73998649453374993314013), (7019, 73811712542892719267092),
  (7028, 73476195799677258128703), (7029, 73438993025173811527843), (7032, 73327476837968379106597), (7042, 72956753192072162931424),
  (7049, 72698157737187096539905), (7050, 72661276687693996043762), (7063, 72183211963769390439933), (7068, 72000026658123434320287),
  (7088, 71271083080177915809013), (7092, 71126021754955209441547), (7107, 70584194233235305814045), (7108, 70548193036952954270898),
  (7128, 69831326419333451992682), (7129, 69795640665857364737422), (7138, 69475142537271139221492), (7143, 69297611322307613053266),
  (7148, 69120453305466132958851), (7164, 68556050148253852459075), (7168, 68415543959319955961856), (7174, 68205229667412482699923),
  (7189, 67681775318352966933298), (7199, 67334651319285731931726), (7204, 67161641618946827384329), (7218, 66679168595093313734098),
  (7229, 66302097908267177412341), (7240, 65926795393673010955170), (7250, 65587141613240041390348), (7259, 65282696256808111772034),
  (7268, 64979425812259117385403), (7269, 64945801508337347732020), (7281, 64543437449235753285804), (7288, 64309684843760832203761),
  (7289, 64276349249667596731801), (7290, 64243028053741125373815), (7291, 64209721252434710094962), (7298, 63976976394957004281637),
  (7309, 63612656272225719710375), (7312, 63513597312593430665641), (7323, 63151482803533392265633), (7326, 63053024339783531984178),
  (7331, 62889212206716409112701), (7333, 62823787128993444511469), (7343, 62497515769206570466339), (7367, 61720254822706459912684),
  (7373, 61527212689293883275776), (7374, 61495088384598125103453), (7379, 61334678300314758834750), (7386, 61110695583855648591575),
  (7402, 60601320076464482053764), (7417, 60127036785099266693097), (7430, 59718531114297150235107), (7432, 59655892905064274108570),
  (7435, 59562039846786747151147), (7440, 59405895871652457633926), (7450, 59094648104360909100393), (7452, 59032564750159819530194),
  (7473, 58384025331059949303621), (7482, 58107939757197209373911), (7483, 58077332293917839338476), (7492, 57802482575844611235433),
  (7503, 57468061899719340970369), (7510, 57256109815591354176412), (7513, 57165477876849149389993), (7523, 56864256876399508051369),
  (7535, 56504586208850174602196), (7539, 56385130109919706623879), (7545, 56206352228524875193271), (7549, 56087437512439347902990),
  (7558, 55820669510874513766378), (7566, 55584459259195459811365), (7569, 55496102529190731678100), (7571, 55437265279271699356396),
  (7576, 55290407293187251428526), (7578, 55231758085931294989111), (7586, 54997697676781078864992), (7599, 54619176652265464988488),
  (7600, 54590153183776925219027), (7604, 54474192735189224838793), (7607, 54387362405098883155438), (7610, 54300651983798552645706),
  (7616, 54127590520034786501097), (7639, 53468615819347547991180), (7649, 53184288772705273229963), (7651, 53127581730866741965563),
  (7655, 53014325811147877427065), (7670, 52591491144335931923578), (7691, 52004480439537162722409), (7696, 51865565722494475380514),
  (7711, 51450776066706150730046), (7712, 51423227487504155493032), (7721, 51175874466778478786369), (7722, 51148455650912512339586),
  (7731, 50902269099279951471017), (7733, 50847703300065893202379), (7741, 50629956856906271433289), (7743, 50575649310655546769157),
  (7771, 49820747946085204961061), (7773, 49767211455059779468098), (7775, 49713726171009053092788), (7797, 49128760708595517013229),
  (7807, 48864905822711573043237), (7811, 48759719584854854929259), (7815, 48654736322412227687213), (7816, 48628522198995526782640),
  (7817, 48602320746403698360705), (7827, 48341002450844221662595), (7834, 48158831761002607994814), (7837, 48080947916171009380618),
  (7844, 47899660066916632016585), (7848, 47796343978575675301348), (7855, 47616024825988863195437), (7858, 47538933551810014977503),
  (7864, 47385089625738122514854), (7874, 47129684895853990840218), (7905, 46345858793303223506128), (7906, 46320773034355658909927),
  (7909, 46245590158612607737151), (7911, 46195530212923857723095), (7914, 46120533192753502529847), (7916, 46070597077246203858934),
  (7984, 44402063228271873813924), (7988, 44305676265518691679879), (8010, 43779021798635150179066), (8012, 43731434987709540091343),
  (8014, 43683896555596968276980), (8088, 41958777250075662683484), (8111, 41435897028535790985935), (8112, 41413305142961038358063),
  (8162, 40298715235896381307081) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r640 : FourthWireRow := ⟨![16640, 14848, 13952, 12544], ![16896, 15104, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q640 : packedRowUnitsInt r640 = 815962752485834 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r640) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r640) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r640)]
  decide +kernel

private def r641 : FourthWireRow := ⟨![16640, 14848, 14080, 12544], ![16896, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q641 : packedRowUnitsInt r641 = 1386664052757251 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r641) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r641) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r641)]
  decide +kernel

private def r642 : FourthWireRow := ⟨![16640, 14848, 14080, 12800], ![16896, 15104, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q642 : packedRowUnitsInt r642 = 1318279229902777 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r642) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r642) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r642)]
  decide +kernel

private def r643 : FourthWireRow := ⟨![16640, 14848, 14336, 12544], ![16896, 15104, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q643 : packedRowUnitsInt r643 = 1073979728248990 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r643) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r643) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r643)]
  decide +kernel

private def r644 : FourthWireRow := ⟨![16640, 15104, 13056, 12800], ![16896, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q644 : packedRowUnitsInt r644 = 2144262506074880 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r644) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r644) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r644)]
  decide +kernel

private def r645 : FourthWireRow := ⟨![16640, 15104, 13696, 12544], ![16896, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q645 : packedRowUnitsInt r645 = 744449178074616 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r645) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r645) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r645)]
  decide +kernel

private def r646 : FourthWireRow := ⟨![16640, 15104, 13824, 12544], ![16896, 15360, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q646 : packedRowUnitsInt r646 = 2054416293826422 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r646) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r646) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r646)]
  decide +kernel

private def r647 : FourthWireRow := ⟨![16640, 15104, 13824, 12800], ![16896, 15360, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q647 : packedRowUnitsInt r647 = 1131803598064671 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r647) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r647) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r647)]
  decide +kernel

private def r648 : FourthWireRow := ⟨![16640, 15360, 13312, 12800], ![16896, 15616, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q648 : packedRowUnitsInt r648 = 1359309996227290 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r648) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r648) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r648)]
  decide +kernel

private def r649 : FourthWireRow := ⟨![16640, 15360, 13568, 12544], ![16896, 15616, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q649 : packedRowUnitsInt r649 = 1100768052211823 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r649) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r649) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r649)]
  decide +kernel

private def r650 : FourthWireRow := ⟨![16640, 15616, 13312, 12544], ![16896, 15872, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q650 : packedRowUnitsInt r650 = 962753483526346 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r650) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r650) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r650)]
  decide +kernel

private def r651 : FourthWireRow := ⟨![16640, 15872, 13056, 12544], ![16896, 16128, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q651 : packedRowUnitsInt r651 = 827724041258888 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r651) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r651) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r651)]
  decide +kernel

private def r652 : FourthWireRow := ⟨![16896, 13568, 13312, 13184], ![17152, 13824, 13440, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q652 : packedRowUnitsInt r652 = 1308670976521089 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r652) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r652) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r652)]
  decide +kernel

private def r653 : FourthWireRow := ⟨![16896, 13568, 13440, 13184], ![17152, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q653 : packedRowUnitsInt r653 = 1293474557767745 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r653) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r653) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r653)]
  decide +kernel

private def r654 : FourthWireRow := ⟨![16896, 13824, 13312, 13056], ![17408, 14080, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q654 : packedRowUnitsInt r654 = 4190924520595194 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r654) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r654) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r654)]
  decide +kernel

private def r655 : FourthWireRow := ⟨![16896, 13824, 13312, 13184], ![17408, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q655 : packedRowUnitsInt r655 = 4549916470531060 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r655) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r655) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r655)]
  decide +kernel

private def r656 : FourthWireRow := ⟨![16896, 13824, 13568, 13056], ![17408, 14080, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q656 : packedRowUnitsInt r656 = 4037078836309278 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r656) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r656) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r656)]
  decide +kernel

private def r657 : FourthWireRow := ⟨![16896, 13824, 13568, 13184], ![17408, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q657 : packedRowUnitsInt r657 = 4345917920827720 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r657) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r657) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r657)]
  decide +kernel

private def r658 : FourthWireRow := ⟨![16896, 13824, 13568, 13312], ![17408, 14080, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q658 : packedRowUnitsInt r658 = 4635987237212647 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r658) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r658) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r658)]
  decide +kernel

private def r659 : FourthWireRow := ⟨![16896, 13824, 13568, 13440], ![17408, 14080, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q659 : packedRowUnitsInt r659 = 4898451180435684 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r659) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r659) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r659)]
  decide +kernel

private def r660 : FourthWireRow := ⟨![16896, 13824, 13696, 12928], ![17152, 14080, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q660 : packedRowUnitsInt r660 = 979357832275182 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r660) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r660) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r660)]
  decide +kernel

private def r661 : FourthWireRow := ⟨![16896, 14080, 13184, 13056], ![17152, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q661 : packedRowUnitsInt r661 = 1053799847401056 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r661) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r661) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r661)]
  decide +kernel

private def r662 : FourthWireRow := ⟨![16896, 14080, 13312, 13056], ![17408, 14336, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q662 : packedRowUnitsInt r662 = 3839549757186925 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r662) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r662) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r662)]
  decide +kernel

private def r663 : FourthWireRow := ⟨![16896, 14080, 13312, 13184], ![17408, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q663 : packedRowUnitsInt r663 = 4124175820648611 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r663) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r663) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r663)]
  decide +kernel

private def r664 : FourthWireRow := ⟨![16896, 14080, 13440, 12928], ![17152, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q664 : packedRowUnitsInt r664 = 932859673826349 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r664) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r664) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r664)]
  decide +kernel

private def r665 : FourthWireRow := ⟨![16896, 14080, 13568, 12864], ![17152, 14336, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q665 : packedRowUnitsInt r665 = 859284063441410 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r665) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r665) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r665)]
  decide +kernel

private def r666 : FourthWireRow := ⟨![16896, 14080, 13568, 12928], ![17152, 14336, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q666 : packedRowUnitsInt r666 = 1752525491422149 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r666) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r666) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r666)]
  decide +kernel

private def r667 : FourthWireRow := ⟨![16896, 14080, 13568, 13056], ![17408, 14336, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q667 : packedRowUnitsInt r667 = 3628713436580422 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r667) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r667) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r667)]
  decide +kernel

private def r668 : FourthWireRow := ⟨![16896, 14080, 13568, 13184], ![17408, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q668 : packedRowUnitsInt r668 = 3855406520135198 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r668) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r668) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r668)]
  decide +kernel

private def r669 : FourthWireRow := ⟨![16896, 14080, 13568, 13312], ![17408, 14336, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q669 : packedRowUnitsInt r669 = 4052197757820849 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r669) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r669) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r669)]
  decide +kernel

private def r670 : FourthWireRow := ⟨![16896, 14080, 13568, 13440], ![17408, 14336, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q670 : packedRowUnitsInt r670 = 4209175931092153 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r670) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r670) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r670)]
  decide +kernel

private def r671 : FourthWireRow := ⟨![16896, 14080, 13824, 12800], ![17408, 14336, 14080, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q671 : packedRowUnitsInt r671 = 2960245090421854 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r671) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r671) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r671)]
  decide +kernel

private def r672 : FourthWireRow := ⟨![16896, 14080, 13824, 12928], ![17408, 14336, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q672 : packedRowUnitsInt r672 = 3172870392421051 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r672) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r672) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r672)]
  decide +kernel

private def r673 : FourthWireRow := ⟨![16896, 14080, 13824, 13056], ![17408, 14336, 14080, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q673 : packedRowUnitsInt r673 = 3363880109159421 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r673) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r673) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r673)]
  decide +kernel

private def r674 : FourthWireRow := ⟨![16896, 14080, 13824, 13184], ![17408, 14336, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q674 : packedRowUnitsInt r674 = 3524064015784415 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r674) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r674) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r674)]
  decide +kernel

private def r675 : FourthWireRow := ⟨![16896, 14080, 13824, 13312], ![17408, 14336, 14080, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q675 : packedRowUnitsInt r675 = 3644370688901061 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r675) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r675) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r675)]
  decide +kernel

private def r676 : FourthWireRow := ⟨![16896, 14080, 13824, 13440], ![17408, 14336, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q676 : packedRowUnitsInt r676 = 3715288966580132 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r676) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r676) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r676)]
  decide +kernel

private def r677 : FourthWireRow := ⟨![16896, 14080, 13824, 13568], ![17408, 14336, 14080, 13696], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q677 : packedRowUnitsInt r677 = 3726780958490898 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r677) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r677) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r677)]
  decide +kernel

private def r678 : FourthWireRow := ⟨![16896, 14080, 13824, 13696], ![17408, 14336, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q678 : packedRowUnitsInt r678 = 3670438580647079 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r678) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r678) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r678)]
  decide +kernel

private def r679 : FourthWireRow := ⟨![16896, 14336, 13184, 12928], ![17152, 14592, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q679 : packedRowUnitsInt r679 = 888031130950225 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r679) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r679) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r679)]
  decide +kernel

private def r680 : FourthWireRow := ⟨![16896, 14336, 13184, 13056], ![17152, 14592, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q680 : packedRowUnitsInt r680 = 958792937768765 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r680) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r680) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r680)]
  decide +kernel

private def r681 : FourthWireRow := ⟨![16896, 14336, 13312, 12864], ![17152, 14592, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q681 : packedRowUnitsInt r681 = 816199467800203 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r681) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r681) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r681)]
  decide +kernel

private def r682 : FourthWireRow := ⟨![16896, 14336, 13312, 12928], ![17152, 14592, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q682 : packedRowUnitsInt r682 = 1661315816684232 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r682) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r682) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r682)]
  decide +kernel

private def r683 : FourthWireRow := ⟨![16896, 14336, 13312, 13056], ![17152, 14592, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q683 : packedRowUnitsInt r683 = 3402716745226332 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r683) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r683) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r683)]
  decide +kernel

private def r684 : FourthWireRow := ⟨![16896, 14336, 13568, 12800], ![17152, 14592, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q684 : packedRowUnitsInt r684 = 5042813226412215 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r684) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r684) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r684)]
  decide +kernel

private def r685 : FourthWireRow := ⟨![16896, 14336, 13568, 13312], ![17408, 14592, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q685 : packedRowUnitsInt r685 = 3381561267202498 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r685) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r685) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r685)]
  decide +kernel

private def r686 : FourthWireRow := ⟨![16896, 14336, 13568, 13440], ![17408, 14592, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q686 : packedRowUnitsInt r686 = 3423197139663314 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r686) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r686) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r686)]
  decide +kernel

private def r687 : FourthWireRow := ⟨![16896, 14336, 13824, 12800], ![17152, 14848, 14336, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q687 : packedRowUnitsInt r687 = 4201095841642785 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r687) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r687) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r687)]
  decide +kernel

private def r688 : FourthWireRow := ⟨![16896, 14336, 13824, 12928], ![17152, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q688 : packedRowUnitsInt r688 = 4337876169234925 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r688) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r688) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r688)]
  decide +kernel

private def r689 : FourthWireRow := ⟨![16896, 14336, 13824, 13056], ![17152, 14848, 14336, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q689 : packedRowUnitsInt r689 = 4396392958642394 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r689) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r689) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r689)]
  decide +kernel

private def r690 : FourthWireRow := ⟨![16896, 14336, 13824, 13184], ![17152, 14848, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q690 : packedRowUnitsInt r690 = 4358579215337778 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r690) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r690) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r690)]
  decide +kernel

private def r691 : FourthWireRow := ⟨![16896, 14336, 13824, 13312], ![17152, 14592, 14336, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q691 : packedRowUnitsInt r691 = 2629391899036366 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r691) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r691) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r691)]
  decide +kernel

private def r692 : FourthWireRow := ⟨![16896, 14336, 13824, 13440], ![17152, 14592, 14336, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q692 : packedRowUnitsInt r692 = 2544416162278703 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r692) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r692) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r692)]
  decide +kernel

private def r693 : FourthWireRow := ⟨![16896, 14336, 13824, 13568], ![17152, 14592, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q693 : packedRowUnitsInt r693 = 2639707825081441 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r693) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r693) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r693)]
  decide +kernel

private def r694 : FourthWireRow := ⟨![16896, 14336, 14080, 13568], ![17152, 14464, 14336, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q694 : packedRowUnitsInt r694 = 1085141841646989 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r694) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r694) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r694)]
  decide +kernel

private def r695 : FourthWireRow := ⟨![16896, 14592, 13056, 12928], ![17152, 14848, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q695 : packedRowUnitsInt r695 = 821488934876042 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r695) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r695) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r695)]
  decide +kernel

private def r696 : FourthWireRow := ⟨![16896, 14592, 13184, 12928], ![17152, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q696 : packedRowUnitsInt r696 = 795741258661948 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r696) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r696) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r696)]
  decide +kernel

private def r697 : FourthWireRow := ⟨![16896, 14592, 13184, 13056], ![17152, 14848, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q697 : packedRowUnitsInt r697 = 847756931292018 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r697) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r697) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r697)]
  decide +kernel

private def r698 : FourthWireRow := ⟨![16896, 14592, 13312, 12800], ![17152, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q698 : packedRowUnitsInt r698 = 2488665493057597 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r698) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r698) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r698)]
  decide +kernel

private def r699 : FourthWireRow := ⟨![16896, 14592, 13312, 12928], ![17152, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q699 : packedRowUnitsInt r699 = 2638513080503032 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r699) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r699) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r699)]
  decide +kernel

private def r700 : FourthWireRow := ⟨![16896, 14592, 13312, 13056], ![17152, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q700 : packedRowUnitsInt r700 = 2760426436798083 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r700) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r700) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r700)]
  decide +kernel

private def r701 : FourthWireRow := ⟨![16896, 14592, 13312, 13184], ![17152, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q701 : packedRowUnitsInt r701 = 2845944717130636 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r701) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r701) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r701)]
  decide +kernel

private def r702 : FourthWireRow := ⟨![16896, 14592, 13568, 13312], ![17408, 14848, 13824, 13440], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q702 : packedRowUnitsInt r702 = 2614282752906727 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r702) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r702) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r702)]
  decide +kernel

private def r703 : FourthWireRow := ⟨![16896, 14592, 13568, 13440], ![17408, 14848, 13824, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q703 : packedRowUnitsInt r703 = 2530748890994410 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r703) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r703) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r703)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r640, r641, r642, r643, r644, r645, r646, r647, r648, r649, r650, r651, r652, r653, r654, r655, r656, r657, r658, r659, r660, r661, r662, r663, r664, r665, r666, r667, r668, r669, r670, r671, r672, r673, r674, r675, r676, r677, r678, r679, r680, r681, r682, r683, r684, r685, r686, r687, r688, r689, r690, r691, r692, r693, r694, r695, r696, r697, r698, r699, r700, r701, r702, r703]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 640 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 640).take 64 := by
  have h := decode_archiveBlock 640 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_640_704 :
    (((originalFourthWireRows.drop 640).take 64).map packedRowUnitsInt).sum = 165356577687926078 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q640, q641, q642, q643, q644, q645, q646, q647, q648, q649, q650, q651, q652, q653, q654, q655, q656, q657, q658, q659, q660, q661, q662, q663, q664, q665, q666, q667, q668, q669, q670, q671, q672, q673, q674, q675, q676, q677, q678, q679, q680, q681, q682, q683, q684, q685, q686, q687, q688, q689, q690, q691, q692, q693, q694, q695, q696, q697, q698, q699, q700, q701, q702, q703]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
