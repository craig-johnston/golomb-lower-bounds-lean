import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40670 : Forces 13 101 9 [1,0,0,0,0,7,5,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step145455 : Forces 13 101 11 [1,8,0,0,0,7,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step224406 : Forces 13 101 12 [1,8,10,0,0,7,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step386811 : Forces 13 101 14 [1,8,10,11,0,7,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step423607 : Forces 13 101 15 [1,8,10,11,13,7,5,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423608 : Forces 13 101 15 [1,8,10,11,13,7,5,14,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423609 : Forces 13 101 15 [1,8,10,11,13,7,5,0,3,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step386812 : Forces 13 101 14 [1,8,10,11,13,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423608⟩, True.intro⟩, step423609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386813 : Forces 13 101 14 [1,8,10,11,0,7,5,13,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step386814 : Forces 13 101 14 [1,8,10,11,0,7,5,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317855 : Forces 13 101 13 [1,8,10,11,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386812⟩, True.intro⟩, True.intro⟩, step386813⟩, True.intro⟩, step386814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224407 : Forces 13 101 12 [1,8,10,11,0,7,5,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317855
  decide +kernel

theorem step224408 : Forces 13 101 12 [1,8,10,0,11,7,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step224409 : Forces 13 101 12 [1,8,10,0,0,7,5,11,3,0,4,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step224410 : Forces 13 101 12 [1,8,10,0,0,7,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step145456 : Forces 13 101 11 [1,8,10,0,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224407⟩, step224408⟩, True.intro⟩, True.intro⟩, step224409⟩, True.intro⟩, step224410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224411 : Forces 13 101 12 [1,8,0,10,0,7,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step386815 : Forces 13 101 14 [1,8,11,10,0,7,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step386816 : Forces 13 101 14 [1,8,11,10,13,7,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step386817 : Forces 13 101 14 [1,8,11,10,0,7,5,13,3,0,4,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step386818 : Forces 13 101 14 [1,8,11,10,0,7,5,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317856 : Forces 13 101 13 [1,8,11,10,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386816⟩, True.intro⟩, True.intro⟩, step386817⟩, True.intro⟩, step386818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224412 : Forces 13 101 12 [1,8,11,10,0,7,5,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317856
  decide +kernel

theorem step386819 : Forces 13 101 14 [1,8,0,10,11,7,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386820 : Forces 13 101 14 [1,8,13,10,11,7,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step386821 : Forces 13 101 14 [1,8,0,10,11,7,5,13,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step386822 : Forces 13 101 14 [1,8,0,10,11,7,5,0,3,13,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c24418820c2),(1,p 0x4c941c420c24318818c2)] ?_
  decide +kernel

theorem step317857 : Forces 13 101 13 [1,8,0,10,11,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386821⟩, True.intro⟩, step386822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224413 : Forces 13 101 12 [1,8,0,10,11,7,5,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317857
  decide +kernel

theorem step224414 : Forces 13 101 12 [1,8,0,10,0,7,5,11,3,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step224415 : Forces 13 101 12 [1,8,0,10,0,7,5,0,3,11,4,2] [] Required := by
  refine priced 10000 [(455,p 0x2a4a0e25061e314824418820c2),(909,p 0x264a0e21061e314824418820c2),(454,p 0x264a0e21061e314824318818c2)] ?_
  decide +kernel

theorem step145457 : Forces 13 101 11 [1,8,0,10,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224412⟩, True.intro⟩, step224413⟩, True.intro⟩, True.intro⟩, step224414⟩, True.intro⟩, step224415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224416 : Forces 13 101 12 [1,8,0,0,10,7,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386823 : Forces 13 101 14 [1,8,11,0,10,7,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423610 : Forces 13 101 15 [1,8,11,13,10,7,5,0,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423611 : Forces 13 101 15 [1,8,11,13,10,7,5,14,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step423612 : Forces 13 101 15 [1,8,11,13,10,7,5,0,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386824 : Forces 13 101 14 [1,8,11,13,10,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step423610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423611⟩, True.intro⟩, step423612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423613 : Forces 13 101 15 [1,8,11,0,10,7,5,13,3,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step423614 : Forces 13 101 15 [1,8,11,14,10,7,5,13,3,0,4,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step423615 : Forces 13 101 15 [1,8,11,0,10,7,5,13,3,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step386825 : Forces 13 101 14 [1,8,11,0,10,7,5,13,3,0,4,2] [] Required := by
  refine splitGap ?_ step423613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386826 : Forces 13 101 14 [1,8,11,0,10,7,5,0,3,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step317858 : Forces 13 101 13 [1,8,11,0,10,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386825⟩, True.intro⟩, step386826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224417 : Forces 13 101 12 [1,8,11,0,10,7,5,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317858
  decide +kernel

theorem step386827 : Forces 13 101 14 [1,8,0,11,10,7,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386828 : Forces 13 101 14 [1,8,13,11,10,7,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step386829 : Forces 13 101 14 [1,8,0,11,10,7,5,13,3,0,4,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step386830 : Forces 13 101 14 [1,8,0,11,10,7,5,0,3,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step317859 : Forces 13 101 13 [1,8,0,11,10,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386829⟩, True.intro⟩, step386830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224418 : Forces 13 101 12 [1,8,0,11,10,7,5,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317859
  decide +kernel

theorem step224419 : Forces 13 101 12 [1,8,0,0,10,7,5,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step224420 : Forces 13 101 12 [1,8,0,0,10,7,5,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step145458 : Forces 13 101 11 [1,8,0,0,10,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224417⟩, step224418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224419⟩, True.intro⟩, step224420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145459 : Forces 13 101 11 [1,8,0,0,0,7,5,10,3,0,4,2] [] Required := by
  refine priced 10002 [(556,p 0xc98a48c5205a8e4cf2c418820c2),(555,p 0x64c52452903cb24418820c2),(2778,p 0x59218c6)] ?_
  decide +kernel

theorem step145460 : Forces 13 101 11 [1,8,0,0,0,7,5,0,3,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x54941c4a0c3cd24418820c2),(1,p 0x26420e3cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step84403 : Forces 13 101 10 [1,8,0,0,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145456⟩, step145457⟩, step145458⟩, True.intro⟩, True.intro⟩, step145459⟩, True.intro⟩, step145460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40671 : Forces 13 101 9 [1,8,0,0,0,7,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84403
  decide +kernel

theorem step84404 : Forces 13 101 10 [1,0,8,0,0,7,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step224421 : Forces 13 101 12 [1,9,8,0,0,7,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step224422 : Forces 13 101 12 [1,9,8,11,0,7,5,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step224423 : Forces 13 101 12 [1,9,8,0,11,7,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step386831 : Forces 13 101 14 [1,9,8,0,0,7,5,11,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step386832 : Forces 13 101 14 [1,9,8,13,0,7,5,11,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e3148),(1666,p 0x294a)] ?_
  decide +kernel

theorem step440838 : Forces 13 101 16 [1,9,8,0,13,7,5,11,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440839 : Forces 13 101 16 [1,9,8,15,13,7,5,11,3,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step440840 : Forces 13 101 16 [1,9,8,0,13,7,5,11,3,15,4,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step423616 : Forces 13 101 15 [1,9,8,0,13,7,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step440838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386833 : Forces 13 101 14 [1,9,8,0,13,7,5,11,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step423616
  decide +kernel

theorem step386834 : Forces 13 101 14 [1,9,8,0,0,7,5,11,3,13,4,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step317860 : Forces 13 101 13 [1,9,8,0,0,7,5,11,3,0,4,2] [] Required := by
  refine splitGap ?_ step386831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386832⟩, step386833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224424 : Forces 13 101 12 [1,9,8,0,0,7,5,11,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317860
  decide +kernel

theorem step224425 : Forces 13 101 12 [1,9,8,0,0,7,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step145461 : Forces 13 101 11 [1,9,8,0,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224422⟩, step224423⟩, True.intro⟩, True.intro⟩, step224424⟩, True.intro⟩, step224425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84405 : Forces 13 101 10 [1,9,8,0,0,7,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145461
  decide +kernel

theorem step84406 : Forces 13 101 10 [1,0,8,9,0,7,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x1931492a4a0e25061e394818a3162882),(882,p 0x1931492a4a0e25061e314814a3122082),(295,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step145462 : Forces 13 101 11 [1,0,8,0,9,7,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386835 : Forces 13 101 14 [1,10,8,0,9,7,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386836 : Forces 13 101 14 [1,10,8,13,9,7,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step386837 : Forces 13 101 14 [1,10,8,0,9,7,5,13,3,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386838 : Forces 13 101 14 [1,10,8,0,9,7,5,0,3,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step317861 : Forces 13 101 13 [1,10,8,0,9,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386837⟩, True.intro⟩, step386838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224426 : Forces 13 101 12 [1,10,8,0,9,7,5,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317861
  decide +kernel

theorem step145463 : Forces 13 101 11 [1,10,8,0,9,7,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step224426
  decide +kernel

theorem step145464 : Forces 13 101 11 [1,0,8,10,9,7,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c2105122082),(834,p 0x193149264a0e21060e1882)] ?_
  decide +kernel

theorem step145465 : Forces 13 101 11 [1,0,8,0,9,7,5,10,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145466 : Forces 13 101 11 [1,0,8,0,9,7,5,0,3,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step84407 : Forces 13 101 10 [1,0,8,0,9,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145463⟩, True.intro⟩, step145464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145465⟩, True.intro⟩, step145466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84408 : Forces 13 101 10 [1,0,8,0,0,7,5,9,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step84409 : Forces 13 101 10 [1,0,8,0,0,7,5,0,3,9,4,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step40672 : Forces 13 101 9 [1,0,8,0,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84405⟩, True.intro⟩, step84406⟩, step84407⟩, True.intro⟩, True.intro⟩, step84408⟩, True.intro⟩, step84409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40673 : Forces 13 101 9 [1,0,0,8,0,7,5,0,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629254941c4a0c3c72905922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step84410 : Forces 13 101 10 [1,0,0,0,8,7,5,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step224427 : Forces 13 101 12 [1,9,0,0,8,7,5,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step224428 : Forces 13 101 12 [1,9,11,0,8,7,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step386839 : Forces 13 101 14 [1,9,0,11,8,7,5,0,3,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386840 : Forces 13 101 14 [1,9,13,11,8,7,5,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step386841 : Forces 13 101 14 [1,9,0,11,8,7,5,13,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step386842 : Forces 13 101 14 [1,9,0,11,8,7,5,0,3,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step317862 : Forces 13 101 13 [1,9,0,11,8,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step386839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386841⟩, True.intro⟩, step386842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224429 : Forces 13 101 12 [1,9,0,11,8,7,5,0,3,0,4,2] [] Required := by
  refine advance 5 7 ?_ step317862
  decide +kernel

theorem step224430 : Forces 13 101 12 [1,9,0,0,8,7,5,11,3,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a38f34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step224431 : Forces 13 101 12 [1,9,0,0,8,7,5,0,3,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step145467 : Forces 13 101 11 [1,9,0,0,8,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step224427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224428⟩, step224429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224430⟩, True.intro⟩, step224431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84411 : Forces 13 101 10 [1,9,0,0,8,7,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145467
  decide +kernel

theorem step145468 : Forces 13 101 11 [1,0,9,0,8,7,5,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145469 : Forces 13 101 11 [1,10,9,0,8,7,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step145470 : Forces 13 101 11 [1,0,9,10,8,7,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c2105122082),(834,p 0x193149264a0e21060e1882)] ?_
  decide +kernel

theorem step145471 : Forces 13 101 11 [1,0,9,0,8,7,5,10,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step145472 : Forces 13 101 11 [1,0,9,0,8,7,5,0,3,10,4,2] [] Required := by
  refine priced 5000 [(156,p 0x32520e250612828f18830e1882),(521,p 0x990838d14830e1882),(52,p 0x12840d14830e1882),(521,p 0x4a1014840e1882)] ?_
  decide +kernel

theorem step84412 : Forces 13 101 10 [1,0,9,0,8,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145469⟩, True.intro⟩, step145470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145471⟩, True.intro⟩, step145472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84413 : Forces 13 101 10 [1,0,0,9,8,7,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(204,p 0x19314932620e290612828941079a3082),(816,p 0x64c52499283894185922082),(409,p 0x3262924c941c48e1882)] ?_
  decide +kernel

theorem step84414 : Forces 13 101 10 [1,0,0,0,8,7,5,9,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step84415 : Forces 13 101 10 [1,0,0,0,8,7,5,0,3,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step40674 : Forces 13 101 9 [1,0,0,0,8,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84411⟩, step84412⟩, step84413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84414⟩, True.intro⟩, step84415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40675 : Forces 13 101 9 [1,0,0,0,0,7,5,8,3,0,4,2] [] Required := by
  refine priced 9998 [(714,p 0x326292314818a38b51899e6922082),(2857,p 0x59238a1082)] ?_
  decide +kernel

theorem step40676 : Forces 13 101 9 [1,0,0,0,0,7,5,0,3,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step18359 : Forces 13 101 8 [1,0,0,0,0,7,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40671⟩, step40672⟩, step40673⟩, step40674⟩, True.intro⟩, True.intro⟩, step40675⟩, True.intro⟩, step40676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18360 : Forces 13 101 8 [1,0,0,0,0,0,5,7,3,0,4,2] [] Required := by
  refine priced 10002 [(133,p 0x64c52462903147329a67962882),(334,p 0x64c524629031472699e5962882),(333,p 0x64c524629031472689e5922082),(467,p 0x2259248e1882),(1200,p 0x59238a1082)] ?_
  decide +kernel

theorem step18361 : Forces 13 101 8 [1,0,0,0,0,0,5,0,3,7,4,2] [] Required := by
  refine priced 10002 [(455,p 0x1525072279e5922082),(454,p 0x1525072279a58e1882),(455,p 0x1325071e69648e1882),(909,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step3242 : Forces 13 101 6 [1,0,0,0,0,0,0,5,3,0,4,2] [] Required := by
  refine priced 9999 [(179,p 0xc98a48c520aa699a6962882),(178,p 0xc98a48c520aa689a5962882),(179,p 0xc98a48c5209a689a5962882),(357,p 0xc98a48c5209a689a5922082),(178,p 0xc98a48c5209a679a5922082),(536,p 0x89a59238a1082),(714,p 0x1a59238a1082)] ?_
  decide +kernel

theorem step3243 : Forces 13 101 6 [1,0,0,0,0,0,0,0,3,5,4,2] [] Required := by
  refine priced 10004 [(455,p 0x32aa679e7922082),(1818,p 0x2689e69638e1882)] ?_
  decide +kernel

theorem step979 : Forces 13 101 5 [1,0,0,0,0,0,0,0,0,3,0,2] [4] Required := by
  refine priced 18 [(1,p 0x64c5a8cb29a689e5962882),(1,p 0x64c5a8ca69a279a4922082),(1,p 0x64c5a89a689e69638e1882)] ?_
  decide +kernel

theorem step8486 : Forces 13 101 7 [1,4,0,0,0,0,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f2c518828c2),(1,p 0x3262d46534d13cd24418820c2),(1,p 0x3262d44d344f34b1c318818c2)] ?_
  decide +kernel

theorem step18362 : Forces 13 101 8 [1,4,6,0,0,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a278a41852082902),(1,p 0x19316a329a689e68841842082102),(1,p 0x19316a269a279a2908)] ?_
  decide +kernel

theorem step18363 : Forces 13 101 8 [1,4,6,7,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

theorem step40677 : Forces 13 101 9 [1,4,6,0,7,0,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step40678 : Forces 13 101 9 [1,4,6,8,7,0,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step84416 : Forces 13 101 10 [1,4,6,0,7,8,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step84417 : Forces 13 101 10 [1,4,6,9,7,8,0,0,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step317863 : Forces 13 101 13 [1,4,6,0,7,8,9,0,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step317864 : Forces 13 101 13 [1,4,6,12,7,8,9,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step386843 : Forces 13 101 14 [1,4,6,0,7,8,9,12,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386844 : Forces 13 101 14 [1,4,6,13,7,8,9,12,0,3,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step423617 : Forces 13 101 15 [1,4,6,0,7,8,9,12,13,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step423618 : Forces 13 101 15 [1,4,6,14,7,8,9,12,13,3,0,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step423619 : Forces 13 101 15 [1,4,6,0,7,8,9,12,13,3,14,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step386845 : Forces 13 101 14 [1,4,6,0,7,8,9,12,13,3,0,2] [] Required := by
  refine splitGap ?_ step423617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423619⟩, True.intro⟩
  decide +kernel

theorem step386846 : Forces 13 101 14 [1,4,6,0,7,8,9,12,0,3,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step317865 : Forces 13 101 13 [1,4,6,0,7,8,9,12,0,3,0,2] [] Required := by
  refine splitGap ?_ step386843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386845⟩, True.intro⟩, step386846⟩, True.intro⟩
  decide +kernel

theorem step317866 : Forces 13 101 13 [1,4,6,0,7,8,9,0,12,3,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step317867 : Forces 13 101 13 [1,4,6,0,7,8,9,0,0,3,12,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step224432 : Forces 13 101 12 [1,4,6,0,7,8,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step317863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317865⟩, step317866⟩, True.intro⟩, step317867⟩, True.intro⟩
  decide +kernel

theorem step145473 : Forces 13 101 11 [1,4,6,0,7,8,9,0,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224432
  decide +kernel

theorem step84418 : Forces 13 101 10 [1,4,6,0,7,8,9,0,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145473
  decide +kernel

theorem step317868 : Forces 13 101 13 [1,4,6,0,7,8,0,9,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step317869 : Forces 13 101 13 [1,4,6,12,7,8,0,9,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step386847 : Forces 13 101 14 [1,4,6,0,7,8,12,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386848 : Forces 13 101 14 [1,4,6,13,7,8,12,9,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step423620 : Forces 13 101 15 [1,4,6,0,7,8,12,9,13,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step423621 : Forces 13 101 15 [1,4,6,14,7,8,12,9,13,3,0,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step423622 : Forces 13 101 15 [1,4,6,0,7,8,12,9,13,3,14,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step386849 : Forces 13 101 14 [1,4,6,0,7,8,12,9,13,3,0,2] [] Required := by
  refine splitGap ?_ step423620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423622⟩, True.intro⟩
  decide +kernel

theorem step386850 : Forces 13 101 14 [1,4,6,0,7,8,12,9,0,3,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step317870 : Forces 13 101 13 [1,4,6,0,7,8,12,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step386847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386849⟩, True.intro⟩, step386850⟩, True.intro⟩
  decide +kernel

theorem step317871 : Forces 13 101 13 [1,4,6,0,7,8,0,9,12,3,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step317872 : Forces 13 101 13 [1,4,6,0,7,8,0,9,0,3,12,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step224433 : Forces 13 101 12 [1,4,6,0,7,8,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step317868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317869⟩, True.intro⟩, True.intro⟩, step317870⟩, True.intro⟩, step317871⟩, True.intro⟩, step317872⟩, True.intro⟩
  decide +kernel

theorem step145474 : Forces 13 101 11 [1,4,6,0,7,8,0,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224433
  decide +kernel

theorem step84419 : Forces 13 101 10 [1,4,6,0,7,8,0,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145474
  decide +kernel

theorem step84420 : Forces 13 101 10 [1,4,6,0,7,8,0,0,9,3,0,2] [] Required := by
  refine priced 10001 [(952,p 0x3262d431692aa90730739468c41852082902),(477,p 0xc98b5113c73982108),(2381,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step84421 : Forces 13 101 10 [1,4,6,0,7,8,0,0,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40679 : Forces 13 101 9 [1,4,6,0,7,8,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84417⟩, True.intro⟩, True.intro⟩, step84418⟩, step84419⟩, step84420⟩, True.intro⟩, step84421⟩, True.intro⟩
  decide +kernel

theorem step84422 : Forces 13 101 10 [1,4,6,0,7,0,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step84423 : Forces 13 101 10 [1,4,6,9,7,0,8,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step317873 : Forces 13 101 13 [1,4,6,0,7,9,8,0,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step317874 : Forces 13 101 13 [1,4,6,12,7,9,8,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step386851 : Forces 13 101 14 [1,4,6,0,7,9,8,12,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386852 : Forces 13 101 14 [1,4,6,13,7,9,8,12,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step386853 : Forces 13 101 14 [1,4,6,0,7,9,8,12,13,3,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step386854 : Forces 13 101 14 [1,4,6,0,7,9,8,12,0,3,13,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step317875 : Forces 13 101 13 [1,4,6,0,7,9,8,12,0,3,0,2] [] Required := by
  refine splitGap ?_ step386851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386853⟩, True.intro⟩, step386854⟩, True.intro⟩
  decide +kernel

theorem step386855 : Forces 13 101 14 [1,4,6,0,7,9,8,0,12,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step386856 : Forces 13 101 14 [1,4,6,13,7,9,8,0,12,3,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step423623 : Forces 13 101 15 [1,4,6,0,7,9,8,13,12,3,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step423624 : Forces 13 101 15 [1,4,6,14,7,9,8,13,12,3,0,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step423625 : Forces 13 101 15 [1,4,6,0,7,9,8,13,12,3,14,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step386857 : Forces 13 101 14 [1,4,6,0,7,9,8,13,12,3,0,2] [] Required := by
  refine splitGap ?_ step423623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423625⟩, True.intro⟩
  decide +kernel

theorem step386858 : Forces 13 101 14 [1,4,6,0,7,9,8,0,12,3,13,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step317876 : Forces 13 101 13 [1,4,6,0,7,9,8,0,12,3,0,2] [] Required := by
  refine splitGap ?_ step386855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386857⟩, True.intro⟩, True.intro⟩, step386858⟩, True.intro⟩
  decide +kernel

theorem step317877 : Forces 13 101 13 [1,4,6,0,7,9,8,0,0,3,12,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step224434 : Forces 13 101 12 [1,4,6,0,7,9,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step317873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317875⟩, step317876⟩, True.intro⟩, step317877⟩, True.intro⟩
  decide +kernel

theorem step145475 : Forces 13 101 11 [1,4,6,0,7,9,8,0,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224434
  decide +kernel

theorem step84424 : Forces 13 101 10 [1,4,6,0,7,9,8,0,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145475
  decide +kernel

theorem step317878 : Forces 13 101 13 [1,4,6,0,7,0,8,9,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step317879 : Forces 13 101 13 [1,4,6,12,7,0,8,9,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x19316a3262502d272a498a20c41061863083182),(104,p 0x19316a3262502d272a498a1cc40e61863083182),(48,p 0x19316a3262502d272a418a1cc40e61863083182),(19,p 0x64c5a8c98940b49c89062873103986),(200,p 0x64c5a8c98940b49c89062863103186),(200,p 0x64c5a8c98940a49c89062863103186),(19,p 0x64c5a8c96940a49c89062863103186),(19,p 0x19316a325a504473143188),(57,p 0xc98b5192d2822398a),(38,p 0xc98b519292822398a),(19,p 0xc98b515292822318a),(915,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step386859 : Forces 13 101 14 [1,4,6,0,7,12,8,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386860 : Forces 13 101 14 [1,4,6,13,7,12,8,9,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step386861 : Forces 13 101 14 [1,4,6,0,7,12,8,9,13,3,0,2] [] Required := by
  refine priced 4999 [(517,p 0x19316a18b48b5a068a41852082902),(345,p 0x64c5a82108)] ?_
  decide +kernel

theorem step386862 : Forces 13 101 14 [1,4,6,0,7,12,8,9,0,3,13,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step317880 : Forces 13 101 13 [1,4,6,0,7,12,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step386859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386861⟩, True.intro⟩, step386862⟩, True.intro⟩
  decide +kernel

theorem step317881 : Forces 13 101 13 [1,4,6,0,7,0,8,9,12,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step317882 : Forces 13 101 13 [1,4,6,0,7,0,8,9,0,3,12,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step224435 : Forces 13 101 12 [1,4,6,0,7,0,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step317878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317879⟩, True.intro⟩, step317880⟩, True.intro⟩, True.intro⟩, step317881⟩, True.intro⟩, step317882⟩, True.intro⟩
  decide +kernel

theorem step145476 : Forces 13 101 11 [1,4,6,0,7,0,8,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224435
  decide +kernel

theorem step84425 : Forces 13 101 10 [1,4,6,0,7,0,8,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145476
  decide +kernel

theorem step84426 : Forces 13 101 10 [1,4,6,0,7,0,8,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262d431692a4a0e3c731458a41842082102),(1666,p 0x8420318c),(1667,p 0x318c)] ?_
  decide +kernel

theorem step84427 : Forces 13 101 10 [1,4,6,0,7,0,8,0,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40680 : Forces 13 101 9 [1,4,6,0,7,0,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84423⟩, True.intro⟩, step84424⟩, True.intro⟩, step84425⟩, step84426⟩, True.intro⟩, step84427⟩, True.intro⟩
  decide +kernel

theorem step84428 : Forces 13 101 10 [1,4,6,0,7,0,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step84429 : Forces 13 101 10 [1,4,6,9,7,0,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step317883 : Forces 13 101 13 [1,4,6,0,7,9,0,8,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step317884 : Forces 13 101 13 [1,4,6,12,7,9,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step386863 : Forces 13 101 14 [1,4,6,0,7,9,12,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386864 : Forces 13 101 14 [1,4,6,13,7,9,12,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step386865 : Forces 13 101 14 [1,4,6,0,7,9,12,8,13,3,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step386866 : Forces 13 101 14 [1,4,6,0,7,9,12,8,0,3,13,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step317885 : Forces 13 101 13 [1,4,6,0,7,9,12,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step386863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386865⟩, True.intro⟩, step386866⟩, True.intro⟩
  decide +kernel

theorem step317886 : Forces 13 101 13 [1,4,6,0,7,9,0,8,12,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x19316a18b48c5a0a92730839468c41862083102),(535,p 0x19316a18b48c5a0a92730839468c41852082902),(179,p 0x19316a18b48c5a0a90730839468c41852082902),(714,p 0x3262d44473982108)] ?_
  decide +kernel

theorem step317887 : Forces 13 101 13 [1,4,6,0,7,9,0,8,0,3,12,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step224436 : Forces 13 101 12 [1,4,6,0,7,9,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step317883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317884⟩, True.intro⟩, True.intro⟩, step317885⟩, True.intro⟩, step317886⟩, True.intro⟩, step317887⟩, True.intro⟩
  decide +kernel

theorem step145477 : Forces 13 101 11 [1,4,6,0,7,9,0,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224436
  decide +kernel

theorem step84430 : Forces 13 101 10 [1,4,6,0,7,9,0,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145477
  decide +kernel

theorem step317888 : Forces 13 101 13 [1,4,6,0,7,0,9,8,0,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step317889 : Forces 13 101 13 [1,4,6,12,7,0,9,8,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x19316a3262502d272a498a20c41061863083182),(104,p 0x19316a3262502d272a498a1cc40e61863083182),(48,p 0x19316a3262502d272a418a1cc40e61863083182),(19,p 0x64c5a8c98940b49c89062873103986),(200,p 0x64c5a8c98940b49c89062863103186),(200,p 0x64c5a8c98940a49c89062863103186),(19,p 0x64c5a8c96940a49c89062863103186),(19,p 0x19316a325a504473143188),(57,p 0xc98b5192d2822398a),(38,p 0xc98b519292822398a),(19,p 0xc98b515292822318a),(915,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step386867 : Forces 13 101 14 [1,4,6,0,7,12,9,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step386868 : Forces 13 101 14 [1,4,6,13,7,12,9,8,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step386869 : Forces 13 101 14 [1,4,6,0,7,12,9,8,13,3,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step423626 : Forces 13 101 15 [1,4,6,0,7,12,9,8,0,3,13,2] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step423627 : Forces 13 101 15 [1,4,6,14,7,12,9,8,0,3,13,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423628 : Forces 13 101 15 [1,4,6,0,7,12,9,8,14,3,13,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step386870 : Forces 13 101 14 [1,4,6,0,7,12,9,8,0,3,13,2] [] Required := by
  refine splitGap ?_ step423626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317890 : Forces 13 101 13 [1,4,6,0,7,12,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step386867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386869⟩, True.intro⟩, step386870⟩, True.intro⟩
  decide +kernel

theorem step317891 : Forces 13 101 13 [1,4,6,0,7,0,9,8,12,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244731458a41842082102)] ?_
  decide +kernel

theorem step317892 : Forces 13 101 13 [1,4,6,0,7,0,9,8,0,3,12,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step224437 : Forces 13 101 12 [1,4,6,0,7,0,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step317888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317889⟩, True.intro⟩, step317890⟩, True.intro⟩, True.intro⟩, step317891⟩, True.intro⟩, step317892⟩, True.intro⟩
  decide +kernel

theorem step145478 : Forces 13 101 11 [1,4,6,0,7,0,9,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step224437
  decide +kernel

theorem step84431 : Forces 13 101 10 [1,4,6,0,7,0,9,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step145478
  decide +kernel

theorem step84432 : Forces 13 101 10 [1,4,6,0,7,0,0,8,9,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x3262d4316918b4154c831468c41852082902),(294,p 0xc98b5113c63142908),(295,p 0xc98b5113463142908),(294,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step84433 : Forces 13 101 10 [1,4,6,0,7,0,0,8,0,3,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step40681 : Forces 13 101 9 [1,4,6,0,7,0,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84429⟩, True.intro⟩, step84430⟩, step84431⟩, True.intro⟩, step84432⟩, True.intro⟩, step84433⟩, True.intro⟩
  decide +kernel

theorem step40682 : Forces 13 101 9 [1,4,6,0,7,0,0,0,8,3,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step40683 : Forces 13 101 9 [1,4,6,0,7,0,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step18364 : Forces 13 101 8 [1,4,6,0,7,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40678⟩, True.intro⟩, step40679⟩, step40680⟩, step40681⟩, step40682⟩, True.intro⟩, step40683⟩, True.intro⟩
  decide +kernel

end Pure13L101
