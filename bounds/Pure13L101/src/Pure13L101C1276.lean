import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37789 : Forces 13 101 9 [1,4,0,0,0,6,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step139903 : Forces 13 101 11 [1,4,8,0,0,6,3,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step139904 : Forces 13 101 11 [1,4,8,10,0,6,3,0,7,0,0,2] [] Required := by
  refine priced 5002 [(54,p 0x32c98a499290714831320a40e51872883942),(215,p 0x6593149264a0e25061e3148),(376,p 0x6593149264a0e21061e3148),(215,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step139905 : Forces 13 101 11 [1,4,8,0,10,6,3,0,7,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x32c98a499310714830941488e41872083902),(1,p 0xcaa529244841c2108),(1,p 0x32a94a4884202108),(1,p 0xc94a5084202108),(2,p 0x325294)] ?_
  decide +kernel

theorem step139906 : Forces 13 101 11 [1,4,8,0,0,6,3,10,7,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step217259 : Forces 13 101 12 [1,4,8,0,0,6,3,0,7,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step217260 : Forces 13 101 12 [1,4,8,11,0,6,3,0,7,10,0,2] [] Required := by
  refine priced 9999 [(175,p 0x19316a18b499310716831320a40e51872883942),(1229,p 0x3262d43169264a0e21061e3148),(175,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step217261 : Forces 13 101 12 [1,4,8,0,11,6,3,0,7,10,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step217262 : Forces 13 101 12 [1,4,8,0,0,6,3,11,7,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step217263 : Forces 13 101 12 [1,4,8,0,0,6,3,0,7,10,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step139907 : Forces 13 101 11 [1,4,8,0,0,6,3,0,7,10,0,2] [] Required := by
  refine splitGap ?_ step217259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217260⟩, step217261⟩, True.intro⟩, True.intro⟩, step217262⟩, True.intro⟩, True.intro⟩, step217263⟩, True.intro⟩
  decide +kernel

theorem step139908 : Forces 13 101 11 [1,4,8,0,0,6,3,0,7,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step79463 : Forces 13 101 10 [1,4,8,0,0,6,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step139903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139904⟩, step139905⟩, True.intro⟩, True.intro⟩, step139906⟩, True.intro⟩, step139907⟩, step139908⟩, True.intro⟩
  decide +kernel

theorem step37790 : Forces 13 101 9 [1,4,8,0,0,6,3,0,7,0,0,2] [] Required := by
  refine advance 5 7 ?_ step79463
  decide +kernel

theorem step37791 : Forces 13 101 9 [1,4,0,8,0,6,3,0,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step139909 : Forces 13 101 11 [1,4,0,0,8,6,3,0,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step139910 : Forces 13 101 11 [1,4,10,0,8,6,3,0,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step139911 : Forces 13 101 11 [1,4,0,10,8,6,3,0,7,0,0,2] [] Required := by
  refine priced 9997 [(163,p 0x32c98a499310718830c41452083c718838c2),(93,p 0x32c98a49529071283094144a083c718838c2),(1026,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step139912 : Forces 13 101 11 [1,4,0,0,8,6,3,10,7,0,0,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step139913 : Forces 13 101 11 [1,4,0,0,8,6,3,0,7,10,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step217264 : Forces 13 101 12 [1,4,0,0,8,6,3,0,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step217265 : Forces 13 101 12 [1,4,11,0,8,6,3,0,7,0,10,2] [] Required := by
  refine priced 25 [(1,p 0xc98a4992d0714830941488e41872083902),(5,p 0x2a529244841c2108),(3,p 0xa5282108)] ?_
  decide +kernel

theorem step217266 : Forces 13 101 12 [1,4,0,11,8,6,3,0,7,0,10,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a499310716830a4144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step217267 : Forces 13 101 12 [1,4,0,0,8,6,3,11,7,0,10,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step381801 : Forces 13 101 14 [1,4,0,0,8,6,3,0,7,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step381802 : Forces 13 101 14 [1,4,13,0,8,6,3,0,7,11,10,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step381803 : Forces 13 101 14 [1,4,0,13,8,6,3,0,7,11,10,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step381804 : Forces 13 101 14 [1,4,0,0,8,6,3,13,7,11,10,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step310250 : Forces 13 101 13 [1,4,0,0,8,6,3,0,7,11,10,2] [] Required := by
  refine splitGap ?_ step381801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381802⟩, step381803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217268 : Forces 13 101 12 [1,4,0,0,8,6,3,0,7,11,10,2] [] Required := by
  refine advance 10 12 ?_ step310250
  decide +kernel

theorem step139914 : Forces 13 101 11 [1,4,0,0,8,6,3,0,7,0,10,2] [] Required := by
  refine splitGap ?_ step217264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217265⟩, step217266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217267⟩, True.intro⟩, step217268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79464 : Forces 13 101 10 [1,4,0,0,8,6,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step139909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139910⟩, step139911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139912⟩, True.intro⟩, step139913⟩, step139914⟩, True.intro⟩
  decide +kernel

theorem step37792 : Forces 13 101 9 [1,4,0,0,8,6,3,0,7,0,0,2] [] Required := by
  refine advance 5 7 ?_ step79464
  decide +kernel

theorem step37793 : Forces 13 101 9 [1,4,0,0,0,6,3,8,7,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x1964b524529044f24418820c2),(667,p 0x3262942c91c318818c2)] ?_
  decide +kernel

theorem step139915 : Forces 13 101 11 [1,4,0,0,0,6,3,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step139916 : Forces 13 101 11 [1,4,10,0,0,6,3,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step139917 : Forces 13 101 11 [1,4,0,10,0,6,3,0,7,8,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step217269 : Forces 13 101 12 [1,4,0,0,10,6,3,0,7,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step217270 : Forces 13 101 12 [1,4,11,0,10,6,3,0,7,8,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step217271 : Forces 13 101 12 [1,4,0,11,10,6,3,0,7,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c24418820c2),(834,p 0x64c5a862d24c941c420c24418820c2)] ?_
  decide +kernel

theorem step217272 : Forces 13 101 12 [1,4,0,0,10,6,3,11,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step217273 : Forces 13 101 12 [1,4,0,0,10,6,3,0,7,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step139918 : Forces 13 101 11 [1,4,0,0,10,6,3,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step217269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217270⟩, step217271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217272⟩, True.intro⟩, True.intro⟩, step217273⟩, True.intro⟩
  decide +kernel

theorem step139919 : Forces 13 101 11 [1,4,0,0,0,6,3,10,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step217274 : Forces 13 101 12 [1,4,0,0,0,6,3,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step217275 : Forces 13 101 12 [1,4,11,0,0,6,3,0,7,8,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step217276 : Forces 13 101 12 [1,4,0,11,0,6,3,0,7,8,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step217277 : Forces 13 101 12 [1,4,0,0,11,6,3,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step217278 : Forces 13 101 12 [1,4,0,0,0,6,3,11,7,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step139920 : Forces 13 101 11 [1,4,0,0,0,6,3,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step217274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217275⟩, step217276⟩, step217277⟩, True.intro⟩, True.intro⟩, step217278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79465 : Forces 13 101 10 [1,4,0,0,0,6,3,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step139915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139916⟩, step139917⟩, step139918⟩, True.intro⟩, True.intro⟩, step139919⟩, True.intro⟩, True.intro⟩, step139920⟩, True.intro⟩
  decide +kernel

theorem step37794 : Forces 13 101 9 [1,4,0,0,0,6,3,0,7,8,0,2] [] Required := by
  refine advance 5 7 ?_ step79465
  decide +kernel

theorem step217279 : Forces 13 101 12 [1,4,0,0,0,6,3,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310251 : Forces 13 101 13 [1,4,11,0,0,6,3,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step381805 : Forces 13 101 14 [1,4,11,12,0,6,3,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step420905 : Forces 13 101 15 [1,4,11,12,13,6,3,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420906 : Forces 13 101 15 [1,4,11,12,13,6,3,14,7,0,8,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step420907 : Forces 13 101 15 [1,4,11,12,13,6,3,0,7,14,8,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step381806 : Forces 13 101 14 [1,4,11,12,13,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step420905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420906⟩, True.intro⟩, step420907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381807 : Forces 13 101 14 [1,4,11,12,0,6,3,13,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step381808 : Forces 13 101 14 [1,4,11,12,0,6,3,0,7,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step310252 : Forces 13 101 13 [1,4,11,12,0,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step381805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381806⟩, True.intro⟩, True.intro⟩, step381807⟩, True.intro⟩, step381808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381809 : Forces 13 101 14 [1,4,11,0,12,6,3,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step420908 : Forces 13 101 15 [1,4,11,13,12,6,3,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420909 : Forces 13 101 15 [1,4,11,13,12,6,3,14,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step420910 : Forces 13 101 15 [1,4,11,13,12,6,3,0,7,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step381810 : Forces 13 101 14 [1,4,11,13,12,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step420908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420909⟩, True.intro⟩, step420910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381811 : Forces 13 101 14 [1,4,11,0,12,6,3,13,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step381812 : Forces 13 101 14 [1,4,11,0,12,6,3,0,7,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step310253 : Forces 13 101 13 [1,4,11,0,12,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step381809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381811⟩, True.intro⟩, step381812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310254 : Forces 13 101 13 [1,4,11,0,0,6,3,12,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step381813 : Forces 13 101 14 [1,4,11,0,0,6,3,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step381814 : Forces 13 101 14 [1,4,11,13,0,6,3,0,7,12,8,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step381815 : Forces 13 101 14 [1,4,11,0,13,6,3,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step381816 : Forces 13 101 14 [1,4,11,0,0,6,3,13,7,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step310255 : Forces 13 101 13 [1,4,11,0,0,6,3,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step381813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381814⟩, step381815⟩, True.intro⟩, True.intro⟩, step381816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217280 : Forces 13 101 12 [1,4,11,0,0,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step310251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310252⟩, step310253⟩, True.intro⟩, True.intro⟩, step310254⟩, True.intro⟩, step310255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310256 : Forces 13 101 13 [1,4,0,11,0,6,3,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step381817 : Forces 13 101 14 [1,4,12,11,0,6,3,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step420911 : Forces 13 101 15 [1,4,12,11,13,6,3,0,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420912 : Forces 13 101 15 [1,4,12,11,13,6,3,14,7,0,8,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step420913 : Forces 13 101 15 [1,4,12,11,13,6,3,0,7,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step381818 : Forces 13 101 14 [1,4,12,11,13,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step420911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420912⟩, True.intro⟩, step420913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381819 : Forces 13 101 14 [1,4,12,11,0,6,3,13,7,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step381820 : Forces 13 101 14 [1,4,12,11,0,6,3,0,7,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step310257 : Forces 13 101 13 [1,4,12,11,0,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step381817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381818⟩, True.intro⟩, True.intro⟩, step381819⟩, True.intro⟩, step381820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381821 : Forces 13 101 14 [1,4,0,11,12,6,3,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381822 : Forces 13 101 14 [1,4,13,11,12,6,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step381823 : Forces 13 101 14 [1,4,0,11,12,6,3,13,7,0,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step381824 : Forces 13 101 14 [1,4,0,11,12,6,3,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step310258 : Forces 13 101 13 [1,4,0,11,12,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step381821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381823⟩, True.intro⟩, step381824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310259 : Forces 13 101 13 [1,4,0,11,0,6,3,12,7,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(417,p 0x1931491e314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step381825 : Forces 13 101 14 [1,4,0,11,0,6,3,0,7,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381826 : Forces 13 101 14 [1,4,13,11,0,6,3,0,7,12,8,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step381827 : Forces 13 101 14 [1,4,0,11,13,6,3,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step381828 : Forces 13 101 14 [1,4,0,11,0,6,3,13,7,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step310260 : Forces 13 101 13 [1,4,0,11,0,6,3,0,7,12,8,2] [] Required := by
  refine splitGap ?_ step381825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381826⟩, True.intro⟩, step381827⟩, True.intro⟩, True.intro⟩, step381828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217281 : Forces 13 101 12 [1,4,0,11,0,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step310256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310257⟩, True.intro⟩, step310258⟩, True.intro⟩, True.intro⟩, step310259⟩, True.intro⟩, step310260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310261 : Forces 13 101 13 [1,4,0,0,11,6,3,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step310262 : Forces 13 101 13 [1,4,12,0,11,6,3,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step381829 : Forces 13 101 14 [1,4,0,12,11,6,3,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step381830 : Forces 13 101 14 [1,4,13,12,11,6,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step381831 : Forces 13 101 14 [1,4,0,12,11,6,3,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step381832 : Forces 13 101 14 [1,4,0,12,11,6,3,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step310263 : Forces 13 101 13 [1,4,0,12,11,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step381829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381831⟩, True.intro⟩, step381832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310264 : Forces 13 101 13 [1,4,0,0,11,6,3,12,7,0,8,2] [] Required := by
  refine priced 10005 [(536,p 0xc98a48c520628e314614a2933c718838c2),(357,p 0xc94a4891c318818c2)] ?_
  decide +kernel

theorem step310265 : Forces 13 101 13 [1,4,0,0,11,6,3,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step217282 : Forces 13 101 12 [1,4,0,0,11,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step310261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310262⟩, step310263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310264⟩, True.intro⟩, step310265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217283 : Forces 13 101 12 [1,4,0,0,0,6,3,11,7,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48a520528e44f24418820c2),(1,p 0x3252923cd24418820c2),(1,p 0x3252923cb24318818c2)] ?_
  decide +kernel

theorem step310266 : Forces 13 101 13 [1,4,0,0,0,6,3,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step381833 : Forces 13 101 14 [1,4,12,0,0,6,3,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step420914 : Forces 13 101 15 [1,4,12,13,0,6,3,0,7,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step439624 : Forces 13 101 16 [1,4,12,13,14,6,3,0,7,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a),(1,p 0x4c941c420c),(1,p 0x26420e)] ?_
  decide +kernel

theorem step439625 : Forces 13 101 16 [1,4,12,13,14,6,3,15,7,11,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step420915 : Forces 13 101 15 [1,4,12,13,14,6,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step439624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420916 : Forces 13 101 15 [1,4,12,13,0,6,3,14,7,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step381834 : Forces 13 101 14 [1,4,12,13,0,6,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step420914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420915⟩, True.intro⟩, True.intro⟩, step420916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381835 : Forces 13 101 14 [1,4,12,0,13,6,3,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step381836 : Forces 13 101 14 [1,4,12,0,0,6,3,13,7,11,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step310267 : Forces 13 101 13 [1,4,12,0,0,6,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step381833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381834⟩, step381835⟩, True.intro⟩, True.intro⟩, step381836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381837 : Forces 13 101 14 [1,4,0,12,0,6,3,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381838 : Forces 13 101 14 [1,4,13,12,0,6,3,0,7,11,8,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step381839 : Forces 13 101 14 [1,4,0,12,13,6,3,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step381840 : Forces 13 101 14 [1,4,0,12,0,6,3,13,7,11,8,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step310268 : Forces 13 101 13 [1,4,0,12,0,6,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step381837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381838⟩, True.intro⟩, step381839⟩, True.intro⟩, True.intro⟩, step381840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310269 : Forces 13 101 13 [1,4,0,0,12,6,3,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310270 : Forces 13 101 13 [1,4,0,0,0,6,3,12,7,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step217284 : Forces 13 101 12 [1,4,0,0,0,6,3,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step310266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310267⟩, step310268⟩, step310269⟩, True.intro⟩, True.intro⟩, step310270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139921 : Forces 13 101 11 [1,4,0,0,0,6,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step217279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217280⟩, step217281⟩, step217282⟩, True.intro⟩, True.intro⟩, step217283⟩, True.intro⟩, step217284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79466 : Forces 13 101 10 [1,4,0,0,0,6,3,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139921
  decide +kernel

theorem step37795 : Forces 13 101 9 [1,4,0,0,0,6,3,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step79466
  decide +kernel

theorem step16935 : Forces 13 101 8 [1,4,0,0,0,6,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step37789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37790⟩, step37791⟩, step37792⟩, True.intro⟩, True.intro⟩, step37793⟩, True.intro⟩, step37794⟩, step37795⟩, True.intro⟩
  decide +kernel

theorem step37796 : Forces 13 101 9 [1,4,0,0,0,6,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step139922 : Forces 13 101 11 [1,4,8,0,0,6,3,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step139923 : Forces 13 101 11 [1,4,8,10,0,6,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step139924 : Forces 13 101 11 [1,4,8,0,10,6,3,0,0,7,0,2] [] Required := by
  refine priced 10001 [(275,p 0x3262d4657290714830941488e41872083902),(367,p 0x64c5a8aa6420e2106162106),(1285,p 0x64c5a8aa2420e2106162106),(367,p 0x19316a2a89083884182108)] ?_
  decide +kernel

theorem step139925 : Forces 13 101 11 [1,4,8,0,0,6,3,10,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step217285 : Forces 13 101 12 [1,4,8,0,0,6,3,0,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step217286 : Forces 13 101 12 [1,4,8,11,0,6,3,0,10,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x19316a18b49529071483111ca40c51852882942),(5,p 0x3262d43169264a0e21061e3148),(1,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step217287 : Forces 13 101 12 [1,4,8,0,11,6,3,0,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step217288 : Forces 13 101 12 [1,4,8,0,0,6,3,11,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step217289 : Forces 13 101 12 [1,4,8,0,0,6,3,0,10,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step139926 : Forces 13 101 11 [1,4,8,0,0,6,3,0,10,7,0,2] [] Required := by
  refine splitGap ?_ step217285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217286⟩, step217287⟩, True.intro⟩, True.intro⟩, step217288⟩, True.intro⟩, True.intro⟩, step217289⟩, True.intro⟩
  decide +kernel

theorem step139927 : Forces 13 101 11 [1,4,8,0,0,6,3,0,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step79467 : Forces 13 101 10 [1,4,8,0,0,6,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step139922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139923⟩, step139924⟩, True.intro⟩, True.intro⟩, step139925⟩, step139926⟩, True.intro⟩, step139927⟩, True.intro⟩
  decide +kernel

theorem step37797 : Forces 13 101 9 [1,4,8,0,0,6,3,0,0,7,0,2] [] Required := by
  refine advance 5 7 ?_ step79467
  decide +kernel

theorem step139928 : Forces 13 101 11 [1,4,0,8,0,6,3,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step139929 : Forces 13 101 11 [1,4,10,8,0,6,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step139930 : Forces 13 101 11 [1,4,0,8,10,6,3,0,0,7,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d4659310714830941442083c718838c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step217290 : Forces 13 101 12 [1,4,0,8,0,6,3,10,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step217291 : Forces 13 101 12 [1,4,11,8,0,6,3,10,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step217292 : Forces 13 101 12 [1,4,0,8,11,6,3,10,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step217293 : Forces 13 101 12 [1,4,0,8,0,6,3,10,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step217294 : Forces 13 101 12 [1,4,0,8,0,6,3,10,0,7,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step139931 : Forces 13 101 11 [1,4,0,8,0,6,3,10,0,7,0,2] [] Required := by
  refine splitGap ?_ step217290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217291⟩, True.intro⟩, step217292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217293⟩, True.intro⟩, step217294⟩, True.intro⟩
  decide +kernel

theorem step139932 : Forces 13 101 11 [1,4,0,8,0,6,3,0,10,7,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step217295 : Forces 13 101 12 [1,4,0,8,0,6,3,0,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step217296 : Forces 13 101 12 [1,4,11,8,0,6,3,0,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step217297 : Forces 13 101 12 [1,4,0,8,11,6,3,0,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381841 : Forces 13 101 14 [1,4,0,8,0,6,3,11,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step381842 : Forces 13 101 14 [1,4,13,8,0,6,3,11,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381843 : Forces 13 101 14 [1,4,0,8,13,6,3,11,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step381844 : Forces 13 101 14 [1,4,0,8,0,6,3,11,13,7,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step310271 : Forces 13 101 13 [1,4,0,8,0,6,3,11,0,7,10,2] [] Required := by
  refine splitGap ?_ step381841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381842⟩, True.intro⟩, step381843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217298 : Forces 13 101 12 [1,4,0,8,0,6,3,11,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step310271
  decide +kernel

theorem step217299 : Forces 13 101 12 [1,4,0,8,0,6,3,0,11,7,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step139933 : Forces 13 101 11 [1,4,0,8,0,6,3,0,0,7,10,2] [] Required := by
  refine splitGap ?_ step217295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217296⟩, True.intro⟩, step217297⟩, True.intro⟩, True.intro⟩, step217298⟩, step217299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79468 : Forces 13 101 10 [1,4,0,8,0,6,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step139928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139929⟩, True.intro⟩, step139930⟩, True.intro⟩, True.intro⟩, step139931⟩, step139932⟩, True.intro⟩, step139933⟩, True.intro⟩
  decide +kernel

theorem step37798 : Forces 13 101 9 [1,4,0,8,0,6,3,0,0,7,0,2] [] Required := by
  refine advance 5 7 ?_ step79468
  decide +kernel

theorem step37799 : Forces 13 101 9 [1,4,0,0,8,6,3,0,0,7,0,2] [] Required := by
  refine priced 9998 [(304,p 0x64c5a8cb2620e29061482933c718838c2),(87,p 0x64c5a8cb2620e29061482913c618830c2),(174,p 0x19316a32990838f1c318818c2),(1261,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step37800 : Forces 13 101 9 [1,4,0,0,0,6,3,8,0,7,0,2] [] Required := by
  refine priced 10000 [(857,p 0x64c5a8b94940a49c4a4c44f24418820c2),(286,p 0x3262d45494a04a4e3cb24418820c2),(571,p 0x19316a2a4a503cb24318818c2),(286,p 0x64c5a84a523491c318818c2),(571,p 0xc5ac2108)] ?_
  decide +kernel

theorem step139934 : Forces 13 101 11 [1,4,0,0,0,6,3,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step139935 : Forces 13 101 11 [1,4,10,0,0,6,3,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step139936 : Forces 13 101 11 [1,4,0,10,0,6,3,0,8,7,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step217300 : Forces 13 101 12 [1,4,0,0,10,6,3,0,8,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step217301 : Forces 13 101 12 [1,4,11,0,10,6,3,0,8,7,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step217302 : Forces 13 101 12 [1,4,0,11,10,6,3,0,8,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254941c4a0c24418820c2),(834,p 0x64c5a862d24c941c420c24418820c2)] ?_
  decide +kernel

theorem step217303 : Forces 13 101 12 [1,4,0,0,10,6,3,11,8,7,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step310272 : Forces 13 101 13 [1,4,0,0,10,6,3,0,8,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step310273 : Forces 13 101 13 [1,4,12,0,10,6,3,0,8,7,11,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step310274 : Forces 13 101 13 [1,4,0,12,10,6,3,0,8,7,11,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step310275 : Forces 13 101 13 [1,4,0,0,10,6,3,12,8,7,11,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step217304 : Forces 13 101 12 [1,4,0,0,10,6,3,0,8,7,11,2] [] Required := by
  refine splitGap ?_ step310272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310273⟩, step310274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139937 : Forces 13 101 11 [1,4,0,0,10,6,3,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step217300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217301⟩, step217302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217303⟩, True.intro⟩, True.intro⟩, step217304⟩, True.intro⟩
  decide +kernel

theorem step139938 : Forces 13 101 11 [1,4,0,0,0,6,3,10,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step217305 : Forces 13 101 12 [1,4,0,0,0,6,3,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step217306 : Forces 13 101 12 [1,4,11,0,0,6,3,0,8,7,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step217307 : Forces 13 101 12 [1,4,0,11,0,6,3,0,8,7,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step217308 : Forces 13 101 12 [1,4,0,0,11,6,3,0,8,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step217309 : Forces 13 101 12 [1,4,0,0,0,6,3,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step139939 : Forces 13 101 11 [1,4,0,0,0,6,3,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step217305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217306⟩, step217307⟩, step217308⟩, True.intro⟩, True.intro⟩, step217309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79469 : Forces 13 101 10 [1,4,0,0,0,6,3,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step139934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139935⟩, step139936⟩, step139937⟩, True.intro⟩, True.intro⟩, step139938⟩, True.intro⟩, True.intro⟩, step139939⟩, True.intro⟩
  decide +kernel

theorem step37801 : Forces 13 101 9 [1,4,0,0,0,6,3,0,8,7,0,2] [] Required := by
  refine advance 5 7 ?_ step79469
  decide +kernel

theorem step217310 : Forces 13 101 12 [1,4,0,0,0,6,3,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step217311 : Forces 13 101 12 [1,4,11,0,0,6,3,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310276 : Forces 13 101 13 [1,4,0,11,0,6,3,0,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step310277 : Forces 13 101 13 [1,4,12,11,0,6,3,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step381845 : Forces 13 101 14 [1,4,0,11,12,6,3,0,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step381846 : Forces 13 101 14 [1,4,13,11,12,6,3,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step381847 : Forces 13 101 14 [1,4,0,11,12,6,3,13,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step420917 : Forces 13 101 15 [1,4,0,11,12,6,3,0,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420918 : Forces 13 101 15 [1,4,14,11,12,6,3,0,13,7,8,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step420919 : Forces 13 101 15 [1,4,0,11,12,6,3,14,13,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step381848 : Forces 13 101 14 [1,4,0,11,12,6,3,0,13,7,8,2] [] Required := by
  refine splitGap ?_ step420917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310278 : Forces 13 101 13 [1,4,0,11,12,6,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step381845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381847⟩, step381848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310279 : Forces 13 101 13 [1,4,0,11,0,6,3,12,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step381849 : Forces 13 101 14 [1,4,0,11,0,6,3,0,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381850 : Forces 13 101 14 [1,4,13,11,0,6,3,0,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step381851 : Forces 13 101 14 [1,4,0,11,13,6,3,0,12,7,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step381852 : Forces 13 101 14 [1,4,0,11,0,6,3,13,12,7,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step310280 : Forces 13 101 13 [1,4,0,11,0,6,3,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step381849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381850⟩, True.intro⟩, step381851⟩, True.intro⟩, True.intro⟩, step381852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217312 : Forces 13 101 12 [1,4,0,11,0,6,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step310276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310277⟩, True.intro⟩, step310278⟩, True.intro⟩, True.intro⟩, step310279⟩, step310280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217313 : Forces 13 101 12 [1,4,0,0,11,6,3,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step217314 : Forces 13 101 12 [1,4,0,0,0,6,3,11,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step310281 : Forces 13 101 13 [1,4,0,0,0,6,3,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310282 : Forces 13 101 13 [1,4,12,0,0,6,3,0,11,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step381853 : Forces 13 101 14 [1,4,0,12,0,6,3,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step381854 : Forces 13 101 14 [1,4,13,12,0,6,3,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420920 : Forces 13 101 15 [1,4,0,12,13,6,3,0,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420921 : Forces 13 101 15 [1,4,14,12,13,6,3,0,11,7,8,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step420922 : Forces 13 101 15 [1,4,0,12,13,6,3,14,11,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step381855 : Forces 13 101 14 [1,4,0,12,13,6,3,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step420920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381856 : Forces 13 101 14 [1,4,0,12,0,6,3,13,11,7,8,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step310283 : Forces 13 101 13 [1,4,0,12,0,6,3,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step381853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381854⟩, True.intro⟩, step381855⟩, True.intro⟩, True.intro⟩, step381856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310284 : Forces 13 101 13 [1,4,0,0,12,6,3,0,11,7,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step310285 : Forces 13 101 13 [1,4,0,0,0,6,3,12,11,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217315 : Forces 13 101 12 [1,4,0,0,0,6,3,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step310281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310282⟩, step310283⟩, step310284⟩, True.intro⟩, True.intro⟩, step310285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139940 : Forces 13 101 11 [1,4,0,0,0,6,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step217310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217311⟩, step217312⟩, step217313⟩, True.intro⟩, True.intro⟩, step217314⟩, step217315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79470 : Forces 13 101 10 [1,4,0,0,0,6,3,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step139940
  decide +kernel

theorem step37802 : Forces 13 101 9 [1,4,0,0,0,6,3,0,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step79470
  decide +kernel

theorem step16936 : Forces 13 101 8 [1,4,0,0,0,6,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step37796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37797⟩, step37798⟩, step37799⟩, True.intro⟩, True.intro⟩, step37800⟩, step37801⟩, True.intro⟩, step37802⟩, True.intro⟩
  decide +kernel

theorem step16937 : Forces 13 101 8 [1,4,0,0,0,6,3,0,0,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step16938 : Forces 13 101 8 [1,4,0,0,0,0,3,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step16939 : Forces 13 101 8 [1,4,7,0,0,0,3,6,0,0,0,2] [] Required := by
  refine priced 10002 [(278,p 0xcb2c94940a49c9a258a41852082902),(555,p 0xcb2a94940949c89e58a41842082102),(278,p 0xcb2a94940949c89e58841842082102),(556,p 0xcb2a92940949c89e58841842082102),(277,p 0x195494a46962108),(834,p 0x65525291a294a),(278,p 0x64a528294a)] ?_
  decide +kernel

end Pure13L101
