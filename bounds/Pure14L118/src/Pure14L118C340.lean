import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30310 : Forces 14 118 11 [1,3,0,0,0,9,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55953 : Forces 14 118 12 [1,3,10,0,0,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step96349 : Forces 14 118 13 [1,3,10,11,0,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step96350 : Forces 14 118 13 [1,3,10,11,12,9,7,0,5,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step96351 : Forces 14 118 13 [1,3,10,11,0,9,7,12,5,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step96352 : Forces 14 118 13 [1,3,10,11,0,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step96353 : Forces 14 118 13 [1,3,10,11,0,9,7,0,5,0,12,6,2] [] Required := by
  refine priced 10002 [(667,p 0xd9aa495250712830f1ca40a51852882942),(1333,p 0xb94a49325071a2948)] ?_
  decide +kernel

theorem step55954 : Forces 14 118 12 [1,3,10,11,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96350⟩, True.intro⟩, True.intro⟩, step96351⟩, True.intro⟩, step96352⟩, step96353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96354 : Forces 14 118 13 [1,3,10,0,11,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step96355 : Forces 14 118 13 [1,3,10,12,11,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(80,p 0x1b6cd524d9483894184a0a),(16,p 0x1b6cd524b9483894184a0a),(605,p 0x1b6cd524b948389418420a),(127,p 0xdb6629254941c4a0c),(159,p 0xdb25a924c941c4a0c),(32,p 0x6d52949264a0e),(255,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step96356 : Forces 14 118 13 [1,3,10,0,11,9,7,12,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step96357 : Forces 14 118 13 [1,3,10,0,11,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step96358 : Forces 14 118 13 [1,3,10,0,11,9,7,0,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step55955 : Forces 14 118 12 [1,3,10,0,11,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96356⟩, True.intro⟩, step96357⟩, step96358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55956 : Forces 14 118 12 [1,3,10,0,0,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55957 : Forces 14 118 12 [1,3,10,0,0,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55958 : Forces 14 118 12 [1,3,10,0,0,9,7,0,5,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step30311 : Forces 14 118 11 [1,3,10,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55954⟩, step55955⟩, True.intro⟩, True.intro⟩, step55956⟩, True.intro⟩, step55957⟩, step55958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55959 : Forces 14 118 12 [1,3,0,10,0,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96359 : Forces 14 118 13 [1,3,11,10,0,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step96360 : Forces 14 118 13 [1,3,11,10,12,9,7,0,5,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step96361 : Forces 14 118 13 [1,3,11,10,0,9,7,12,5,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step138088 : Forces 14 118 14 [1,3,11,10,0,9,7,0,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step138089 : Forces 14 118 14 [1,3,11,10,13,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step138090 : Forces 14 118 14 [1,3,11,10,0,9,7,13,5,12,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step138091 : Forces 14 118 14 [1,3,11,10,0,9,7,0,5,12,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step96362 : Forces 14 118 13 [1,3,11,10,0,9,7,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step138088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138089⟩, True.intro⟩, True.intro⟩, step138090⟩, True.intro⟩, True.intro⟩, step138091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96363 : Forces 14 118 13 [1,3,11,10,0,9,7,0,5,0,12,6,2] [] Required := by
  refine priced 10002 [(667,p 0xd9aa495250712830f1ca40a51852882942),(1333,p 0xb94a49325071a2948)] ?_
  decide +kernel

theorem step55960 : Forces 14 118 12 [1,3,11,10,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96360⟩, True.intro⟩, True.intro⟩, step96361⟩, True.intro⟩, step96362⟩, step96363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96364 : Forces 14 118 13 [1,3,0,10,11,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96365 : Forces 14 118 13 [1,3,12,10,11,9,7,0,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96366 : Forces 14 118 13 [1,3,0,10,11,9,7,12,5,0,0,6,2] [] Required := by
  refine priced 15 [(1,p 0x6db35491aa40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step96367 : Forces 14 118 13 [1,3,0,10,11,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96368 : Forces 14 118 13 [1,3,0,10,11,9,7,0,5,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step55961 : Forces 14 118 12 [1,3,0,10,11,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96366⟩, True.intro⟩, step96367⟩, step96368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55962 : Forces 14 118 12 [1,3,0,10,0,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55963 : Forces 14 118 12 [1,3,0,10,0,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step96369 : Forces 14 118 13 [1,3,0,10,0,9,7,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96370 : Forces 14 118 13 [1,3,12,10,0,9,7,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138092 : Forces 14 118 14 [1,3,0,10,12,9,7,0,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138093 : Forces 14 118 14 [1,3,13,10,12,9,7,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163987 : Forces 14 118 15 [1,3,0,10,12,9,7,13,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163988 : Forces 14 118 15 [1,3,14,10,12,9,7,13,5,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163989 : Forces 14 118 15 [1,3,0,10,12,9,7,13,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138094 : Forces 14 118 14 [1,3,0,10,12,9,7,13,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step163987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138095 : Forces 14 118 14 [1,3,0,10,12,9,7,0,5,13,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step96371 : Forces 14 118 13 [1,3,0,10,12,9,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step138092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138094⟩, True.intro⟩, step138095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96372 : Forces 14 118 13 [1,3,0,10,0,9,7,12,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step96373 : Forces 14 118 13 [1,3,0,10,0,9,7,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55964 : Forces 14 118 12 [1,3,0,10,0,9,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96370⟩, True.intro⟩, step96371⟩, True.intro⟩, True.intro⟩, step96372⟩, True.intro⟩, step96373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30312 : Forces 14 118 11 [1,3,0,10,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55960⟩, True.intro⟩, step55961⟩, True.intro⟩, True.intro⟩, step55962⟩, True.intro⟩, step55963⟩, step55964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55965 : Forces 14 118 12 [1,3,0,0,10,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step96374 : Forces 14 118 13 [1,3,11,0,10,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step96375 : Forces 14 118 13 [1,3,11,12,10,9,7,0,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step96376 : Forces 14 118 13 [1,3,11,0,10,9,7,12,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step138096 : Forces 14 118 14 [1,3,11,0,10,9,7,0,5,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138097 : Forces 14 118 14 [1,3,11,13,10,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab50d5a4b9483894184a0a),(1539,p 0xb5ac4210)] ?_
  decide +kernel

theorem step138098 : Forces 14 118 14 [1,3,11,0,10,9,7,13,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step138099 : Forces 14 118 14 [1,3,11,0,10,9,7,0,5,12,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step96377 : Forces 14 118 13 [1,3,11,0,10,9,7,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step138096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138098⟩, True.intro⟩, True.intro⟩, step138099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138100 : Forces 14 118 14 [1,3,11,0,10,9,7,0,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step138101 : Forces 14 118 14 [1,3,11,13,10,9,7,0,5,0,12,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd524b9483894184a0a),(1539,p 0xa5284210)] ?_
  decide +kernel

theorem step138102 : Forces 14 118 14 [1,3,11,0,10,9,7,13,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step138103 : Forces 14 118 14 [1,3,11,0,10,9,7,0,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96378 : Forces 14 118 13 [1,3,11,0,10,9,7,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138102⟩, True.intro⟩, step138103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55966 : Forces 14 118 12 [1,3,11,0,10,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96376⟩, True.intro⟩, step96377⟩, step96378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96379 : Forces 14 118 13 [1,3,0,11,10,9,7,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step96380 : Forces 14 118 13 [1,3,12,11,10,9,7,0,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step96381 : Forces 14 118 13 [1,3,0,11,10,9,7,12,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step96382 : Forces 14 118 13 [1,3,0,11,10,9,7,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138104 : Forces 14 118 14 [1,3,0,11,10,9,7,0,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138105 : Forces 14 118 14 [1,3,13,11,10,9,7,0,5,0,12,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step138106 : Forces 14 118 14 [1,3,0,11,10,9,7,13,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step138107 : Forces 14 118 14 [1,3,0,11,10,9,7,0,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96383 : Forces 14 118 13 [1,3,0,11,10,9,7,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138106⟩, True.intro⟩, step138107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55967 : Forces 14 118 12 [1,3,0,11,10,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96381⟩, True.intro⟩, step96382⟩, step96383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55968 : Forces 14 118 12 [1,3,0,0,10,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55969 : Forces 14 118 12 [1,3,0,0,10,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55970 : Forces 14 118 12 [1,3,0,0,10,9,7,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30313 : Forces 14 118 11 [1,3,0,0,10,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55966⟩, step55967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55968⟩, True.intro⟩, step55969⟩, step55970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55971 : Forces 14 118 12 [1,3,0,0,0,9,7,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step55972 : Forces 14 118 12 [1,3,11,0,0,9,7,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step96384 : Forces 14 118 13 [1,3,0,11,0,9,7,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96385 : Forces 14 118 13 [1,3,12,11,0,9,7,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96386 : Forces 14 118 13 [1,3,0,11,12,9,7,10,5,0,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step96387 : Forces 14 118 13 [1,3,0,11,0,9,7,10,5,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step138108 : Forces 14 118 14 [1,3,0,11,0,9,7,10,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138109 : Forces 14 118 14 [1,3,13,11,0,9,7,10,5,0,12,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138110 : Forces 14 118 14 [1,3,0,11,13,9,7,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step138111 : Forces 14 118 14 [1,3,0,11,0,9,7,10,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96388 : Forces 14 118 13 [1,3,0,11,0,9,7,10,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138109⟩, True.intro⟩, step138110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55973 : Forces 14 118 12 [1,3,0,11,0,9,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96385⟩, True.intro⟩, step96386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96387⟩, step96388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55974 : Forces 14 118 12 [1,3,0,0,11,9,7,10,5,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0xdb66a92294814a38f2c518828c2),(2,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step55975 : Forces 14 118 12 [1,3,0,0,0,9,7,10,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step55976 : Forces 14 118 12 [1,3,0,0,0,9,7,10,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30314 : Forces 14 118 11 [1,3,0,0,0,9,7,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55972⟩, step55973⟩, step55974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55975⟩, step55976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55977 : Forces 14 118 12 [1,3,0,0,0,9,7,0,5,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step55978 : Forces 14 118 12 [1,3,11,0,0,9,7,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55979 : Forces 14 118 12 [1,3,0,11,0,9,7,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step96389 : Forces 14 118 13 [1,3,0,0,11,9,7,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96390 : Forces 14 118 13 [1,3,12,0,11,9,7,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96391 : Forces 14 118 13 [1,3,0,12,11,9,7,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96392 : Forces 14 118 13 [1,3,0,0,11,9,7,12,5,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step96393 : Forces 14 118 13 [1,3,0,0,11,9,7,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step55980 : Forces 14 118 12 [1,3,0,0,11,9,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96390⟩, step96391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96392⟩, True.intro⟩, True.intro⟩, step96393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55981 : Forces 14 118 12 [1,3,0,0,0,9,7,11,5,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55982 : Forces 14 118 12 [1,3,0,0,0,9,7,0,5,10,11,6,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c4a0c44f2c518828c2),(357,p 0x4c941c420c3cb24418820c2),(358,p 0x4c941c420c3cb24318818c2)] ?_
  decide +kernel

theorem step30315 : Forces 14 118 11 [1,3,0,0,0,9,7,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step55977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55978⟩, step55979⟩, step55980⟩, True.intro⟩, True.intro⟩, step55981⟩, True.intro⟩, True.intro⟩, step55982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30316 : Forces 14 118 11 [1,3,0,0,0,9,7,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step16411 : Forces 14 118 10 [1,3,0,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30311⟩, step30312⟩, step30313⟩, True.intro⟩, True.intro⟩, step30314⟩, True.intro⟩, step30315⟩, step30316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30317 : Forces 14 118 11 [1,3,0,0,0,0,7,9,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step30318 : Forces 14 118 11 [1,3,10,0,0,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step55983 : Forces 14 118 12 [1,3,0,10,0,0,7,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step55984 : Forces 14 118 12 [1,3,11,10,0,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55985 : Forces 14 118 12 [1,3,0,10,11,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step96394 : Forces 14 118 13 [1,3,0,10,0,11,7,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96395 : Forces 14 118 13 [1,3,12,10,0,11,7,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138112 : Forces 14 118 14 [1,3,0,10,12,11,7,9,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step138113 : Forces 14 118 14 [1,3,13,10,12,11,7,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138114 : Forces 14 118 14 [1,3,0,10,12,11,7,9,5,13,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138115 : Forces 14 118 14 [1,3,0,10,12,11,7,9,5,0,13,6,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step96396 : Forces 14 118 13 [1,3,0,10,12,11,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138114⟩, step138115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96397 : Forces 14 118 13 [1,3,0,10,0,11,7,9,5,12,0,6,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step96398 : Forces 14 118 13 [1,3,0,10,0,11,7,9,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step55986 : Forces 14 118 12 [1,3,0,10,0,11,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96395⟩, True.intro⟩, step96396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96397⟩, step96398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55987 : Forces 14 118 12 [1,3,0,10,0,0,7,9,5,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step96399 : Forces 14 118 13 [1,3,0,10,0,0,7,9,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step96400 : Forces 14 118 13 [1,3,12,10,0,0,7,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138116 : Forces 14 118 14 [1,3,0,10,12,0,7,9,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138117 : Forces 14 118 14 [1,3,13,10,12,0,7,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step174963 : Forces 14 118 16 [1,3,0,10,12,13,7,9,5,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174964 : Forces 14 118 16 [1,3,15,10,12,13,7,9,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174965 : Forces 14 118 16 [1,3,0,10,12,13,7,9,5,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step163990 : Forces 14 118 15 [1,3,0,10,12,13,7,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step174963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138118 : Forces 14 118 14 [1,3,0,10,12,13,7,9,5,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step163990
  decide +kernel

theorem step138119 : Forces 14 118 14 [1,3,0,10,12,0,7,9,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step96401 : Forces 14 118 13 [1,3,0,10,12,0,7,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step138116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138117⟩, True.intro⟩, True.intro⟩, step138118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96402 : Forces 14 118 13 [1,3,0,10,0,12,7,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step96403 : Forces 14 118 13 [1,3,0,10,0,0,7,9,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55988 : Forces 14 118 12 [1,3,0,10,0,0,7,9,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96400⟩, True.intro⟩, step96401⟩, step96402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30319 : Forces 14 118 11 [1,3,0,10,0,0,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55984⟩, True.intro⟩, step55985⟩, step55986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55987⟩, step55988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55989 : Forces 14 118 12 [1,3,0,0,10,0,7,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step55990 : Forces 14 118 12 [1,3,11,0,10,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55991 : Forces 14 118 12 [1,3,0,11,10,0,7,9,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step55992 : Forces 14 118 12 [1,3,0,0,10,11,7,9,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step55993 : Forces 14 118 12 [1,3,0,0,10,0,7,9,5,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step55994 : Forces 14 118 12 [1,3,0,0,10,0,7,9,5,0,11,6,2] [] Required := by
  refine priced 4998 [(222,p 0x1b35491aa40b51c992628f2c518828c2),(889,p 0x54a52478c628b1c318818c2),(111,p 0x294a0c630b1c318818c2),(778,p 0x2108)] ?_
  decide +kernel

theorem step30320 : Forces 14 118 11 [1,3,0,0,10,0,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55990⟩, step55991⟩, True.intro⟩, step55992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55993⟩, step55994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55995 : Forces 14 118 12 [1,3,0,0,0,10,7,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step55996 : Forces 14 118 12 [1,3,11,0,0,10,7,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step96404 : Forces 14 118 13 [1,3,0,11,0,10,7,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step96405 : Forces 14 118 13 [1,3,12,11,0,10,7,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step96406 : Forces 14 118 13 [1,3,0,11,12,10,7,9,5,0,0,6,2] [] Required := by
  refine priced 9997 [(526,p 0x6db35491aa40b51c528c3c618830c2),(1053,p 0xdaa52921c318818c2)] ?_
  decide +kernel

theorem step96407 : Forces 14 118 13 [1,3,0,11,0,10,7,9,5,12,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step138120 : Forces 14 118 14 [1,3,0,11,0,10,7,9,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138121 : Forces 14 118 14 [1,3,13,11,0,10,7,9,5,0,12,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138122 : Forces 14 118 14 [1,3,0,11,13,10,7,9,5,0,12,6,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40b51c528c34618830c2),(1429,p 0x2a52921c318818c2)] ?_
  decide +kernel

theorem step138123 : Forces 14 118 14 [1,3,0,11,0,10,7,9,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96408 : Forces 14 118 13 [1,3,0,11,0,10,7,9,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step138120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138121⟩, True.intro⟩, step138122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55997 : Forces 14 118 12 [1,3,0,11,0,10,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96405⟩, True.intro⟩, step96406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96407⟩, step96408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55998 : Forces 14 118 12 [1,3,0,0,11,10,7,9,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step55999 : Forces 14 118 12 [1,3,0,0,0,10,7,9,5,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56000 : Forces 14 118 12 [1,3,0,0,0,10,7,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30321 : Forces 14 118 11 [1,3,0,0,0,10,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55996⟩, step55997⟩, step55998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55999⟩, step56000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30322 : Forces 14 118 11 [1,3,0,0,0,0,7,9,5,10,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step30323 : Forces 14 118 11 [1,3,0,0,0,0,7,9,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step16412 : Forces 14 118 10 [1,3,0,0,0,0,7,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30318⟩, step30319⟩, step30320⟩, step30321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30322⟩, step30323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30324 : Forces 14 118 11 [1,3,0,0,0,0,7,0,5,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step30325 : Forces 14 118 11 [1,3,10,0,0,0,7,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step30326 : Forces 14 118 11 [1,3,0,10,0,0,7,0,5,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step56001 : Forces 14 118 12 [1,3,0,0,10,0,7,0,5,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56002 : Forces 14 118 12 [1,3,11,0,10,0,7,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step56003 : Forces 14 118 12 [1,3,0,11,10,0,7,0,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step96409 : Forces 14 118 13 [1,3,0,0,10,11,7,0,5,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step138124 : Forces 14 118 14 [1,3,12,0,10,11,7,0,5,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138125 : Forces 14 118 14 [1,3,12,13,10,11,7,0,5,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138126 : Forces 14 118 14 [1,3,12,0,10,11,7,13,5,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step138127 : Forces 14 118 14 [1,3,12,0,10,11,7,0,5,9,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step96410 : Forces 14 118 13 [1,3,12,0,10,11,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step138124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138126⟩, True.intro⟩, True.intro⟩, step138127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96411 : Forces 14 118 13 [1,3,0,12,10,11,7,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96412 : Forces 14 118 13 [1,3,0,0,10,11,7,12,5,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step96413 : Forces 14 118 13 [1,3,0,0,10,11,7,0,5,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56004 : Forces 14 118 12 [1,3,0,0,10,11,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step96409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96410⟩, step96411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96412⟩, True.intro⟩, True.intro⟩, step96413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56005 : Forces 14 118 12 [1,3,0,0,10,0,7,11,5,9,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step56006 : Forces 14 118 12 [1,3,0,0,10,0,7,0,5,9,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30327 : Forces 14 118 11 [1,3,0,0,10,0,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step56001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56002⟩, step56003⟩, True.intro⟩, step56004⟩, True.intro⟩, step56005⟩, True.intro⟩, True.intro⟩, step56006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56007 : Forces 14 118 12 [1,3,0,0,0,10,7,0,5,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step56008 : Forces 14 118 12 [1,3,11,0,0,10,7,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step56009 : Forces 14 118 12 [1,3,0,11,0,10,7,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step96414 : Forces 14 118 13 [1,3,0,0,11,10,7,0,5,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step138128 : Forces 14 118 14 [1,3,12,0,11,10,7,0,5,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138129 : Forces 14 118 14 [1,3,12,13,11,10,7,0,5,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138130 : Forces 14 118 14 [1,3,12,0,11,10,7,13,5,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step138131 : Forces 14 118 14 [1,3,12,0,11,10,7,0,5,9,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step96415 : Forces 14 118 13 [1,3,12,0,11,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step138128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138130⟩, True.intro⟩, True.intro⟩, step138131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96416 : Forces 14 118 13 [1,3,0,12,11,10,7,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96417 : Forces 14 118 13 [1,3,0,0,11,10,7,12,5,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step96418 : Forces 14 118 13 [1,3,0,0,11,10,7,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step56010 : Forces 14 118 12 [1,3,0,0,11,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step96414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96415⟩, step96416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96417⟩, True.intro⟩, True.intro⟩, step96418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56011 : Forces 14 118 12 [1,3,0,0,0,10,7,11,5,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step56012 : Forces 14 118 12 [1,3,0,0,0,10,7,0,5,9,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30328 : Forces 14 118 11 [1,3,0,0,0,10,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step56007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56008⟩, step56009⟩, step56010⟩, True.intro⟩, True.intro⟩, step56011⟩, True.intro⟩, True.intro⟩, step56012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30329 : Forces 14 118 11 [1,3,0,0,0,0,7,10,5,9,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step30330 : Forces 14 118 11 [1,3,0,0,0,0,7,0,5,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step16413 : Forces 14 118 10 [1,3,0,0,0,0,7,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step30324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30325⟩, step30326⟩, step30327⟩, step30328⟩, True.intro⟩, step30329⟩, True.intro⟩, True.intro⟩, step30330⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
