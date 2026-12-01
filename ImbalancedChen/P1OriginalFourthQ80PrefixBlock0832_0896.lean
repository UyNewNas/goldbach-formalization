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
  (5632, 142349901322925189184556), (5739, 135730503788881210209893), (5845, 129415962969472970133349), (5951, 123336366583916382310101),
  (5977, 121880262353429470280473), (6085, 115976758648401566173385), (6194, 110250398390769980568949), (6223, 108765243878673304406483),
  (6302, 104799733883962172766482), (6361, 101913623910379440250691), (6428, 98713040960000644992856), (6476, 96469589649783931974603),
  (6499, 95409072942484037675774), (6537, 93677262437924219441879), (6556, 92820798401087778607134), (6586, 91481206006275221659548),
  (6606, 90596745768322688912388), (6612, 90332743067490305171667), (6616, 90157082789133037931696), (6667, 87941238754600732722786),
  (6707, 86233988495361412433733), (6727, 85390377822766033268448), (6737, 84971061202812218125019), (6751, 84386794879625933319880),
  (6767, 83723015538423389242540), (6777, 83310287719245667133940), (6796, 82530610634637652320406), (6827, 81271116696410006290857),
  (6832, 81069430185181122596728), (6857, 80067040015591014478718), (6867, 79668894219743825096578), (6882, 79074673852755800623320),
  (6897, 78484039368820650427759), (6910, 77975046245012153917723), (6912, 77896977204504847539986), (6918, 77663149562318748389550),
  (6933, 77081065981302510611925), (6938, 76887825454473936919718), (6948, 76502522429388514772429), (6964, 75889296169822486350453),
  (6965, 75851102390495964523132), (6980, 75280066374069764177897), (6988, 74976945135326342134263), (6993, 74787998800475030408086),
  (7005, 74336107452711244722494), (7008, 74223482530969929172749), (7021, 73737045585643411053431), (7043, 72919765088693404343612),
  (7046, 72808892592592377333325), (7066, 72073255125151473409554), (7068, 72000026658123434320287), (7072, 71853752208190129204084),
  (7076, 71707720867961876014997), (7078, 71634796288136358625753), (7083, 71452750275511599166633), (7103, 70728349678682776329253),
  (7107, 70584194233235305814045), (7108, 70548193036952954270898), (7128, 69831326419333451992682), (7133, 69653047414618225058079),
  (7148, 69120453305466132958851), (7158, 68767255012710251542013), (7178, 68065316457092086561562), (7184, 67855890530303888325343),
  (7197, 67403958227152361882139), (7199, 67334651319285731931726), (7214, 66816724538901345778910), (7227, 66370524557070683306288),
  (7229, 66302097908267177412341), (7230, 66267906505146186383686), (7239, 65960840865498111040007), (7240, 65926795393673010955170),
  (7242, 65858748166325779126939), (7249, 65621041513951198827982), (7250, 65587141613240041390348), (7269, 64945801508337347732020),
  (7270, 64912191673746354982730), (7271, 64878596304917513978535), (7273, 64811448950277285294879), (7291, 64209721252434710094962),
  (7302, 63844295469721084139646), (7319, 63282960666236144533052), (7324, 63118649042107653177856), (7325, 63085829555360617175145),
  (7327, 63020233391868722379748), (7332, 62856492544535517132589), (7346, 62399911579976517695454), (7349, 62302435170361781174039),
  (7353, 62172665229921171982929), (7371, 61591503614169778410082), (7377, 61398800060005325908306), (7379, 61334678300314758834750),
  (7384, 61174620298236145278738), (7388, 61046827106105796417102), (7389, 61014913947361165481425), (7392, 60919258750363951303281),
  (7394, 60855558817346974350113), (7398, 60728327303584477624751), (7399, 60696554478507757746304), (7412, 60284781823383633677075),
  (7419, 60064036464111070798476), (7437, 59499540605389490462918), (7440, 59405895871652457633926), (7455, 58939543466738065480215),
  (7461, 58753874058424239757673), (7463, 58692094722326023687220), (7470, 58476301478651702474758), (7472, 58414770278919089629891),
  (7476, 58291873055269839984067), (7485, 58016158554171938505862), (7498, 57619866080975852103557), (7503, 57468061899719340970369),
  (7505, 57407435894242939082053), (7513, 57165477876849149389993), (7517, 57044826099437054155584), (7518, 57014697205790721982903),
  (7524, 56834209615152667265091), (7525, 56804175947742065584522), (7529, 56684177150452197790462), (7533, 56564395590622528144973),
  (7537, 56444831057388640896313), (7545, 56206352228524875193271), (7547, 56146867834162156559544), (7555, 55909470720960179881387),
  (7558, 55820669510874513766378), (7560, 55761536120360587396745), (7564, 55643431020633376275561), (7566, 55584459259195459811365),
  (7570, 55466677182727571725867), (7586, 54997697676781078864992), (7597, 54677263639440557890285), (7607, 54387362405098883155438),
  (7609, 54329542139732428329716), (7617, 54098793491380869386296), (7618, 54070009753772799239058), (7629, 53754264931760655331926),
  (7645, 53297861147490610023628), (7649, 53184288772705273229963), (7660, 52873052206968633639263), (7670, 52591491144335931923578),
  (7680, 52311242306580915984101), (7691, 52004480439537162722409), (7701, 51726977015654611068931), (7716, 51313163043119767486765),
  (7722, 51148455650912512339586), (7733, 50847703300065893202379), (7734, 50820439789569694434298), (7742, 50602796635195829411361),
  (7743, 50575649310655546769157), (7754, 50277879070274735391099), (7756, 50223906328489827007428), (7764, 50008529273740986936835),
  (7767, 49927974647155259340438), (7771, 49820747946085204961061), (7775, 49713726171009053092788), (7793, 49234658889800339204289),
  (7795, 49181684330091386925237), (7802, 48996674349803692231816), (7803, 48970295229999680054572), (7813, 48707202593823871893377),
  (7814, 48680963119679483009693), (7816, 48628522198995526782640), (7823, 48445377948849827077823), (7843, 47925520547675255976909),
  (7853, 47667481771390865357331), (7858, 47538933551810014977503), (7865, 47359492832041765839450), (7869, 47257230864035714321893),
  (7871, 47206174962384561754478), (7872, 47180665771724175339836), (7879, 47002451349198054706025), (7890, 46723635440649198501752),
  (7942, 45425922713422705253308), (7947, 45302901449567874076544), (7952, 45180187238098190003202), (7957, 45057779715467342358798),
  (7963, 44911295006492989395606), (7968, 44789560922252016261028), (7969, 44765250780461931589706), (7972, 44692393653140772258881),
  (7973, 44668132367081759569934), (7984, 44402063228271873813924), (7987, 44329754753798482521988), (8011, 43755222344392823424845),
  (8032, 43258223949315919449756), (8052, 42789828025227217614103), (8067, 42441677373368872587721), (8070, 42372369897170687131445),
  (8071, 42349291269798514725739), (8092, 41867391070288368396326), (8121, 41210509437415784828340), (8150, 40563541847968928410550),
  (8151, 40541408632440187575255), (8171, 40101198879717338494515), (8172, 40079310909424405497739) ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

private def r832 : FourthWireRow := ⟨![17408, 14848, 13056, 12928], ![17920, 15360, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q832 : packedRowUnitsInt r832 = 4169495939936709 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r832) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r832) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r832)]
  decide +kernel

private def r833 : FourthWireRow := ⟨![17408, 14848, 13312, 12800], ![17664, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q833 : packedRowUnitsInt r833 = 3551111170586050 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r833) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r833) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r833)]
  decide +kernel

private def r834 : FourthWireRow := ⟨![17408, 14848, 13312, 13056], ![17664, 15104, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q834 : packedRowUnitsInt r834 = 3490660775672396 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r834) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r834) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r834)]
  decide +kernel

private def r835 : FourthWireRow := ⟨![17408, 14848, 13568, 12544], ![17664, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q835 : packedRowUnitsInt r835 = 1645221728233398 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r835) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r835) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r835)]
  decide +kernel

private def r836 : FourthWireRow := ⟨![17408, 14848, 13824, 12544], ![17664, 15360, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q836 : packedRowUnitsInt r836 = 2207828405930141 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r836) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r836) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r836)]
  decide +kernel

private def r837 : FourthWireRow := ⟨![17408, 14848, 13824, 12800], ![17664, 15104, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q837 : packedRowUnitsInt r837 = 1316662047687872 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r837) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r837) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r837)]
  decide +kernel

private def r838 : FourthWireRow := ⟨![17408, 14848, 14080, 12544], ![17664, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q838 : packedRowUnitsInt r838 = 1073641805909697 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r838) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r838) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r838)]
  decide +kernel

private def r839 : FourthWireRow := ⟨![17408, 14848, 14336, 12288], ![17664, 15104, 14592, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q839 : packedRowUnitsInt r839 = 863141246945526 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r839) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r839) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r839)]
  decide +kernel

private def r840 : FourthWireRow := ⟨![17408, 15104, 13312, 12544], ![17664, 15360, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q840 : packedRowUnitsInt r840 = 2606202397195389 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r840) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r840) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r840)]
  decide +kernel

private def r841 : FourthWireRow := ⟨![17408, 15104, 13312, 12800], ![17664, 15360, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q841 : packedRowUnitsInt r841 = 2532153840485046 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r841) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r841) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r841)]
  decide +kernel

private def r842 : FourthWireRow := ⟨![17408, 15104, 13312, 13056], ![17664, 15360, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q842 : packedRowUnitsInt r842 = 1368324314474135 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r842) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r842) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r842)]
  decide +kernel

private def r843 : FourthWireRow := ⟨![17408, 15360, 13056, 12544], ![17664, 15616, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q843 : packedRowUnitsInt r843 = 1375800444737501 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r843) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r843) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r843)]
  decide +kernel

private def r844 : FourthWireRow := ⟨![17408, 15360, 13056, 12800], ![17664, 15616, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q844 : packedRowUnitsInt r844 = 1359456475506698 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r844) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r844) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r844)]
  decide +kernel

private def r845 : FourthWireRow := ⟨![17408, 15360, 13312, 12544], ![17664, 15616, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q845 : packedRowUnitsInt r845 = 1101787595371106 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r845) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r845) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r845)]
  decide +kernel

private def r846 : FourthWireRow := ⟨![17408, 15616, 12800, 12544], ![17664, 15872, 13312, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q846 : packedRowUnitsInt r846 = 2094587000538133 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r846) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r846) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r846)]
  decide +kernel

private def r847 : FourthWireRow := ⟨![17408, 15872, 12800, 12544], ![17664, 16128, 13056, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q847 : packedRowUnitsInt r847 = 829005837224998 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r847) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r847) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r847)]
  decide +kernel

private def r848 : FourthWireRow := ⟨![17664, 13312, 13184, 13056], ![17920, 13568, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q848 : packedRowUnitsInt r848 = 1258436580091577 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r848) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r848) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r848)]
  decide +kernel

private def r849 : FourthWireRow := ⟨![17664, 13568, 13184, 13056], ![17920, 13824, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q849 : packedRowUnitsInt r849 = 1209598936390798 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r849) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r849) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r849)]
  decide +kernel

private def r850 : FourthWireRow := ⟨![17664, 13568, 13312, 13056], ![17920, 13824, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q850 : packedRowUnitsInt r850 = 4412455747984874 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r850) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r850) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r850)]
  decide +kernel

private def r851 : FourthWireRow := ⟨![17664, 13824, 13184, 13056], ![17920, 14080, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q851 : packedRowUnitsInt r851 = 1103872713939355 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r851) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r851) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r851)]
  decide +kernel

private def r852 : FourthWireRow := ⟨![17664, 13824, 13312, 12928], ![17920, 14080, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q852 : packedRowUnitsInt r852 = 1922253100470449 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r852) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r852) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r852)]
  decide +kernel

private def r853 : FourthWireRow := ⟨![17664, 13824, 13312, 13056], ![17920, 14080, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q853 : packedRowUnitsInt r853 = 4017799530467376 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r853) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r853) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r853)]
  decide +kernel

private def r854 : FourthWireRow := ⟨![17664, 13824, 13568, 12864], ![17920, 14080, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q854 : packedRowUnitsInt r854 = 904168156156644 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r854) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r854) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r854)]
  decide +kernel

private def r855 : FourthWireRow := ⟨![17664, 13824, 13568, 12928], ![17920, 14080, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q855 : packedRowUnitsInt r855 = 1846829111971167 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r855) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r855) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r855)]
  decide +kernel

private def r856 : FourthWireRow := ⟨![17664, 13824, 13568, 13056], ![17920, 14080, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q856 : packedRowUnitsInt r856 = 3811724601831368 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r856) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r856) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r856)]
  decide +kernel

private def r857 : FourthWireRow := ⟨![17664, 14080, 13056, 12928], ![17920, 14336, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q857 : packedRowUnitsInt r857 = 951701325093552 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r857) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r857) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r857)]
  decide +kernel

private def r858 : FourthWireRow := ⟨![17664, 14080, 13184, 12928], ![17920, 14336, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q858 : packedRowUnitsInt r858 = 933480368367344 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r858) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r858) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r858)]
  decide +kernel

private def r859 : FourthWireRow := ⟨![17664, 14080, 13184, 13056], ![17920, 14336, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q859 : packedRowUnitsInt r859 = 1009636237445516 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r859) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r859) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r859)]
  decide +kernel

private def r860 : FourthWireRow := ⟨![17664, 14080, 13312, 12864], ![17920, 14336, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q860 : packedRowUnitsInt r860 = 859944764895766 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r860) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r860) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r860)]
  decide +kernel

private def r861 : FourthWireRow := ⟨![17664, 14080, 13312, 12928], ![17920, 14336, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q861 : packedRowUnitsInt r861 = 1753012299197572 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r861) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r861) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r861)]
  decide +kernel

private def r862 : FourthWireRow := ⟨![17664, 14080, 13312, 13056], ![17920, 14336, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q862 : packedRowUnitsInt r862 = 3605029946047861 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r862) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r862) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r862)]
  decide +kernel

private def r863 : FourthWireRow := ⟨![17664, 14080, 13568, 12800], ![17920, 14336, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q863 : packedRowUnitsInt r863 = 5368381601531583 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r863) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r863) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r863)]
  decide +kernel

private def r864 : FourthWireRow := ⟨![17664, 14336, 13056, 12928], ![17920, 14592, 13184, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q864 : packedRowUnitsInt r864 = 866985484558384 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r864) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r864) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r864)]
  decide +kernel

private def r865 : FourthWireRow := ⟨![17664, 14336, 13184, 12800], ![17920, 14592, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q865 : packedRowUnitsInt r865 = 1497271686338952 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r865) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r865) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r865)]
  decide +kernel

private def r866 : FourthWireRow := ⟨![17664, 14336, 13184, 13056], ![17920, 14592, 13312, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q866 : packedRowUnitsInt r866 = 899357214611188 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r866) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r866) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r866)]
  decide +kernel

private def r867 : FourthWireRow := ⟨![17664, 14336, 13312, 12800], ![17920, 14848, 13568, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q867 : packedRowUnitsInt r867 = 2587214886418322 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r867) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r867) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r867)]
  decide +kernel

private def r868 : FourthWireRow := ⟨![17664, 14336, 13312, 12928], ![17920, 14848, 13568, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q868 : packedRowUnitsInt r868 = 2745843502540583 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r868) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r868) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r868)]
  decide +kernel

private def r869 : FourthWireRow := ⟨![17664, 14336, 13312, 13056], ![17920, 14848, 13568, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q869 : packedRowUnitsInt r869 = 2877097294531354 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r869) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r869) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r869)]
  decide +kernel

private def r870 : FourthWireRow := ⟨![17664, 14336, 13312, 13184], ![17920, 14848, 13568, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q870 : packedRowUnitsInt r870 = 2973236844755504 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r870) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r870) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r870)]
  decide +kernel

private def r871 : FourthWireRow := ⟨![17664, 14336, 13568, 12800], ![17920, 14848, 13824, 12928], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q871 : packedRowUnitsInt r871 = 2356923928502023 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r871) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r871) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r871)]
  decide +kernel

private def r872 : FourthWireRow := ⟨![17664, 14336, 13568, 12928], ![17920, 14848, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q872 : packedRowUnitsInt r872 = 2457103983863885 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r872) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r872) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r872)]
  decide +kernel

private def r873 : FourthWireRow := ⟨![17664, 14336, 13568, 13056], ![17920, 14848, 13824, 13184], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q873 : packedRowUnitsInt r873 = 2521012753864112 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r873) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r873) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r873)]
  decide +kernel

private def r874 : FourthWireRow := ⟨![17664, 14336, 13568, 13184], ![17920, 14848, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q874 : packedRowUnitsInt r874 = 2538960094775532 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r874) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r874) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r874)]
  decide +kernel

private def r875 : FourthWireRow := ⟨![17664, 14336, 13824, 12800], ![17920, 14592, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q875 : packedRowUnitsInt r875 = 4027419172259027 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r875) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r875) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r875)]
  decide +kernel

private def r876 : FourthWireRow := ⟨![17664, 14336, 13824, 13056], ![17920, 14592, 14336, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q876 : packedRowUnitsInt r876 = 4046703333943566 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r876) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r876) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r876)]
  decide +kernel

private def r877 : FourthWireRow := ⟨![17664, 14336, 13824, 13312], ![17920, 14592, 14080, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q877 : packedRowUnitsInt r877 = 2237341306832958 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r877) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r877) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r877)]
  decide +kernel

private def r878 : FourthWireRow := ⟨![17664, 14336, 13824, 13568], ![17920, 14464, 14080, 13824], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q878 : packedRowUnitsInt r878 = 1080738639499727 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r878) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r878) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r878)]
  decide +kernel

private def r879 : FourthWireRow := ⟨![17664, 14336, 13952, 12544], ![17920, 14592, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q879 : packedRowUnitsInt r879 = 1038499470573091 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r879) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r879) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r879)]
  decide +kernel

private def r880 : FourthWireRow := ⟨![17664, 14336, 14080, 12544], ![17920, 14592, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q880 : packedRowUnitsInt r880 = 1855058645172304 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r880) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r880) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r880)]
  decide +kernel

private def r881 : FourthWireRow := ⟨![17664, 14336, 14080, 13312], ![17920, 14592, 14208, 13568], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q881 : packedRowUnitsInt r881 = 887393958029689 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r881) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r881) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r881)]
  decide +kernel

private def r882 : FourthWireRow := ⟨![17664, 14592, 13056, 12800], ![17920, 14848, 13312, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q882 : packedRowUnitsInt r882 = 2614322352239279 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r882) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r882) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r882)]
  decide +kernel

private def r883 : FourthWireRow := ⟨![17664, 14592, 13696, 12544], ![17920, 14848, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q883 : packedRowUnitsInt r883 = 966246420422033 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r883) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r883) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r883)]
  decide +kernel

private def r884 : FourthWireRow := ⟨![17664, 14592, 13824, 12544], ![17920, 14848, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q884 : packedRowUnitsInt r884 = 2982472152959250 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r884) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r884) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r884)]
  decide +kernel

private def r885 : FourthWireRow := ⟨![17664, 14592, 13824, 12800], ![17920, 14848, 14336, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q885 : packedRowUnitsInt r885 = 2978426118579353 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r885) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r885) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r885)]
  decide +kernel

private def r886 : FourthWireRow := ⟨![17664, 14592, 13824, 13056], ![17920, 14848, 14080, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q886 : packedRowUnitsInt r886 = 1644033646508965 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r886) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r886) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r886)]
  decide +kernel

private def r887 : FourthWireRow := ⟨![17664, 14592, 14080, 12416], ![17920, 14848, 14336, 12544], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q887 : packedRowUnitsInt r887 = 760562626126390 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r887) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r887) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r887)]
  decide +kernel

private def r888 : FourthWireRow := ⟨![17664, 14592, 14336, 12544], ![17920, 14848, 14592, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q888 : packedRowUnitsInt r888 = 1114723415447971 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r888) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r888) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r888)]
  decide +kernel

private def r889 : FourthWireRow := ⟨![17664, 14848, 13312, 12800], ![17920, 15104, 13824, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q889 : packedRowUnitsInt r889 = 3340183329823370 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r889) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r889) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r889)]
  decide +kernel

private def r890 : FourthWireRow := ⟨![17664, 14848, 13312, 13056], ![17920, 15104, 13824, 13312], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q890 : packedRowUnitsInt r890 = 3177628664981922 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r890) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r890) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r890)]
  decide +kernel

private def r891 : FourthWireRow := ⟨![17664, 14848, 13440, 12544], ![17920, 15104, 13568, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q891 : packedRowUnitsInt r891 = 895893034682507 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r891) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r891) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r891)]
  decide +kernel

private def r892 : FourthWireRow := ⟨![17664, 14848, 13568, 12544], ![17920, 15104, 13824, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q892 : packedRowUnitsInt r892 = 1565720687915346 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r892) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r892) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r892)]
  decide +kernel

private def r893 : FourthWireRow := ⟨![17664, 14848, 13824, 12544], ![17920, 15104, 14080, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q893 : packedRowUnitsInt r893 = 1289454998111966 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r893) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r893) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r893)]
  decide +kernel

private def r894 : FourthWireRow := ⟨![17664, 14848, 13824, 12800], ![17920, 15104, 14080, 13056], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q894 : packedRowUnitsInt r894 = 1170175000259131 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r894) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r894) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r894)]
  decide +kernel

private def r895 : FourthWireRow := ⟨![17664, 14848, 14080, 12544], ![17920, 15104, 14336, 12800], 14⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q895 : packedRowUnitsInt r895 = 956109224034335 := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r895) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r895) hidx]
  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r895)]
  decide +kernel

private def archivedRows : List FourthWireRow := [r832, r833, r834, r835, r836, r837, r838, r839, r840, r841, r842, r843, r844, r845, r846, r847, r848, r849, r850, r851, r852, r853, r854, r855, r856, r857, r858, r859, r860, r861, r862, r863, r864, r865, r866, r867, r868, r869, r870, r871, r872, r873, r874, r875, r876, r877, r878, r879, r880, r881, r882, r883, r884, r885, r886, r887, r888, r889, r890, r891, r892, r893, r894, r895]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = archiveBlockBytes 832 64 := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop 832).take 64 := by
  have h := decode_archiveBlock 832 64
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem block_units_832_896 :
    (((originalFourthWireRows.drop 832).take 64).map packedRowUnitsInt).sum = 131503519921479616 := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    q832, q833, q834, q835, q836, q837, q838, q839, q840, q841, q842, q843, q844, q845, q846, q847, q848, q849, q850, q851, q852, q853, q854, q855, q856, q857, q858, q859, q860, q861, q862, q863, q864, q865, q866, q867, q868, q869, q870, q871, q872, q873, q874, q875, q876, q877, q878, q879, q880, q881, q882, q883, q884, q885, q886, q887, q888, q889, q890, q891, q892, q893, q894, q895]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
