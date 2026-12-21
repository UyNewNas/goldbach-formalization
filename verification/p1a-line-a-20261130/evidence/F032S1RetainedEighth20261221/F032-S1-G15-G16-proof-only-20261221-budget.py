from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec=52
U0=F(680932614173843,10**14)
u=F(145007961227048312210593427530128000784681,11807308407697609823574244952794825721118720000)
K1=F(3380883,500000)
G=[3507783546602,1005163763573,136378695993,96281257455,4209783419,3908979560,1525398138,187855687,387157212,236377744,846201484,500857555,50721206,11743733,94105689,1543640141]
R14=F(sum(G[:14]),10**14); U14=U0-R14
T=U14+2*u-K1
q=2**96
G15,G16=F(74558208451675327462975,q),F(1222997719565324892497827,q)
S1readable=F(sum(G[14:]),10**14)
pick=F(790845968550146268433692,q)
for name,x in [('G1_14_readable_credit',R14),('parent6_upper_before_reserves',U14),('threshold_T',T),('need_G16_if_full_G15',T-G15),('G15',G15),('G16',G16),('G15_G16',G15+G16),('G15G16_margin',G15+G16-T),('readable_margin',S1readable-T),('G16_2579_omit_G15_margin',pick-T),('minimum_total_G1_16_saving',U0+2*u-K1)]:
 print(name,str(x),Decimal(x.numerator)/Decimal(x.denominator))
print('lowest_Q96_integer_strictly_above_T',int(T*q)+1)
