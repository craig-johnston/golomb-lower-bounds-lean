import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33083 : Forces 13 101 9 [1,3,0,6,7,0,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step33084 : Forces 13 101 9 [1,3,8,6,7,0,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step70984 : Forces 13 101 10 [1,3,0,6,7,8,0,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step70985 : Forces 13 101 10 [1,3,9,6,7,8,0,0,5,0,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step128938 : Forces 13 101 11 [1,3,0,6,7,8,9,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step128939 : Forces 13 101 11 [1,3,10,6,7,8,9,0,5,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step128940 : Forces 13 101 11 [1,3,0,6,7,8,9,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128941 : Forces 13 101 11 [1,3,0,6,7,8,9,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step203614 : Forces 13 101 12 [1,3,0,6,7,8,9,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203615 : Forces 13 101 12 [1,3,11,6,7,8,9,0,5,0,10,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step203616 : Forces 13 101 12 [1,3,0,6,7,8,9,11,5,0,10,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step203617 : Forces 13 101 12 [1,3,0,6,7,8,9,0,5,11,10,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step128942 : Forces 13 101 11 [1,3,0,6,7,8,9,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203616⟩, True.intro⟩, step203617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70986 : Forces 13 101 10 [1,3,0,6,7,8,9,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step128938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128940⟩, True.intro⟩, step128941⟩, step128942⟩, True.intro⟩
  decide +kernel

theorem step70987 : Forces 13 101 10 [1,3,0,6,7,8,0,9,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step128943 : Forces 13 101 11 [1,3,0,6,7,8,0,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step128944 : Forces 13 101 11 [1,3,10,6,7,8,0,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step203618 : Forces 13 101 12 [1,3,0,6,7,8,10,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203619 : Forces 13 101 12 [1,3,11,6,7,8,10,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step203620 : Forces 13 101 12 [1,3,0,6,7,8,10,11,5,9,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step203621 : Forces 13 101 12 [1,3,0,6,7,8,10,0,5,9,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step128945 : Forces 13 101 11 [1,3,0,6,7,8,10,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step203618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203620⟩, True.intro⟩, True.intro⟩, step203621⟩, True.intro⟩
  decide +kernel

theorem step128946 : Forces 13 101 11 [1,3,0,6,7,8,0,10,5,9,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128947 : Forces 13 101 11 [1,3,0,6,7,8,0,0,5,9,10,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step70988 : Forces 13 101 10 [1,3,0,6,7,8,0,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step128943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128945⟩, step128946⟩, True.intro⟩, True.intro⟩, step128947⟩, True.intro⟩
  decide +kernel

theorem step128948 : Forces 13 101 11 [1,3,0,6,7,8,0,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step128949 : Forces 13 101 11 [1,3,10,6,7,8,0,0,5,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step294356 : Forces 13 101 13 [1,3,0,6,7,8,10,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294357 : Forces 13 101 13 [1,3,12,6,7,8,10,0,5,0,9,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step294358 : Forces 13 101 13 [1,3,0,6,7,8,10,12,5,0,9,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step294359 : Forces 13 101 13 [1,3,0,6,7,8,10,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step203622 : Forces 13 101 12 [1,3,0,6,7,8,10,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294358⟩, True.intro⟩, step294359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128950 : Forces 13 101 11 [1,3,0,6,7,8,10,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203622
  decide +kernel

theorem step128951 : Forces 13 101 11 [1,3,0,6,7,8,0,10,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128952 : Forces 13 101 11 [1,3,0,6,7,8,0,0,5,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step70989 : Forces 13 101 10 [1,3,0,6,7,8,0,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step128948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128950⟩, step128951⟩, True.intro⟩, step128952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33085 : Forces 13 101 9 [1,3,0,6,7,8,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step70984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70986⟩, step70987⟩, True.intro⟩, step70988⟩, step70989⟩, True.intro⟩
  decide +kernel

theorem step70990 : Forces 13 101 10 [1,3,0,6,7,0,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step70991 : Forces 13 101 10 [1,3,9,6,7,0,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step128953 : Forces 13 101 11 [1,3,0,6,7,9,8,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step128954 : Forces 13 101 11 [1,3,10,6,7,9,8,0,5,0,0,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step128955 : Forces 13 101 11 [1,3,0,6,7,9,8,10,5,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98a48c520528e34518828c2),(588,p 0x1964c5245a902c518828c2),(589,p 0xcb252921c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step203623 : Forces 13 101 12 [1,3,0,6,7,9,8,0,5,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203624 : Forces 13 101 12 [1,3,11,6,7,9,8,0,5,10,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step203625 : Forces 13 101 12 [1,3,0,6,7,9,8,11,5,10,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203626 : Forces 13 101 12 [1,3,0,6,7,9,8,0,5,10,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step128956 : Forces 13 101 11 [1,3,0,6,7,9,8,0,5,10,0,2] [] Required := by
  refine splitGap ?_ step203623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203625⟩, True.intro⟩, True.intro⟩, step203626⟩, True.intro⟩
  decide +kernel

theorem step203627 : Forces 13 101 12 [1,3,0,6,7,9,8,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step203628 : Forces 13 101 12 [1,3,11,6,7,9,8,0,5,0,10,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step203629 : Forces 13 101 12 [1,3,0,6,7,9,8,11,5,0,10,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203630 : Forces 13 101 12 [1,3,0,6,7,9,8,0,5,11,10,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128957 : Forces 13 101 11 [1,3,0,6,7,9,8,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step203627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203629⟩, True.intro⟩, step203630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70992 : Forces 13 101 10 [1,3,0,6,7,9,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step128953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128955⟩, True.intro⟩, step128956⟩, step128957⟩, True.intro⟩
  decide +kernel

theorem step70993 : Forces 13 101 10 [1,3,0,6,7,0,8,9,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step128958 : Forces 13 101 11 [1,3,0,6,7,0,8,0,5,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step128959 : Forces 13 101 11 [1,3,10,6,7,0,8,0,5,9,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step203631 : Forces 13 101 12 [1,3,0,6,7,10,8,0,5,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203632 : Forces 13 101 12 [1,3,11,6,7,10,8,0,5,9,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step203633 : Forces 13 101 12 [1,3,0,6,7,10,8,11,5,9,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step203634 : Forces 13 101 12 [1,3,0,6,7,10,8,0,5,9,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step128960 : Forces 13 101 11 [1,3,0,6,7,10,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step203631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203633⟩, True.intro⟩, True.intro⟩, step203634⟩, True.intro⟩
  decide +kernel

theorem step128961 : Forces 13 101 11 [1,3,0,6,7,0,8,10,5,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step203635 : Forces 13 101 12 [1,3,0,6,7,0,8,0,5,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203636 : Forces 13 101 12 [1,3,11,6,7,0,8,0,5,9,10,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step203637 : Forces 13 101 12 [1,3,0,6,7,11,8,0,5,9,10,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step203638 : Forces 13 101 12 [1,3,0,6,7,0,8,11,5,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step128962 : Forces 13 101 11 [1,3,0,6,7,0,8,0,5,9,10,2] [] Required := by
  refine splitGap ?_ step203635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203636⟩, True.intro⟩, True.intro⟩, step203637⟩, True.intro⟩, step203638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70994 : Forces 13 101 10 [1,3,0,6,7,0,8,0,5,9,0,2] [] Required := by
  refine splitGap ?_ step128958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128959⟩, True.intro⟩, True.intro⟩, step128960⟩, True.intro⟩, step128961⟩, True.intro⟩, True.intro⟩, step128962⟩, True.intro⟩
  decide +kernel

theorem step128963 : Forces 13 101 11 [1,3,0,6,7,0,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step128964 : Forces 13 101 11 [1,3,10,6,7,0,8,0,5,0,9,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step294360 : Forces 13 101 13 [1,3,0,6,7,10,8,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294361 : Forces 13 101 13 [1,3,12,6,7,10,8,0,5,0,9,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step294362 : Forces 13 101 13 [1,3,0,6,7,10,8,12,5,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294363 : Forces 13 101 13 [1,3,0,6,7,10,8,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step203639 : Forces 13 101 12 [1,3,0,6,7,10,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294362⟩, True.intro⟩, step294363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128965 : Forces 13 101 11 [1,3,0,6,7,10,8,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203639
  decide +kernel

theorem step128966 : Forces 13 101 11 [1,3,0,6,7,0,8,10,5,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step294364 : Forces 13 101 13 [1,3,0,6,7,0,8,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294365 : Forces 13 101 13 [1,3,12,6,7,0,8,0,5,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step294366 : Forces 13 101 13 [1,3,0,6,7,12,8,0,5,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294367 : Forces 13 101 13 [1,3,0,6,7,0,8,12,5,10,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step203640 : Forces 13 101 12 [1,3,0,6,7,0,8,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step294364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294365⟩, True.intro⟩, True.intro⟩, step294366⟩, True.intro⟩, step294367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128967 : Forces 13 101 11 [1,3,0,6,7,0,8,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step203640
  decide +kernel

theorem step70995 : Forces 13 101 10 [1,3,0,6,7,0,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step128963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128964⟩, True.intro⟩, True.intro⟩, step128965⟩, True.intro⟩, step128966⟩, True.intro⟩, step128967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33086 : Forces 13 101 9 [1,3,0,6,7,0,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step70990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70991⟩, True.intro⟩, True.intro⟩, step70992⟩, True.intro⟩, step70993⟩, True.intro⟩, step70994⟩, step70995⟩, True.intro⟩
  decide +kernel

theorem step33087 : Forces 13 101 9 [1,3,0,6,7,0,0,8,5,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step33088 : Forces 13 101 9 [1,3,0,6,7,0,0,0,5,8,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step70996 : Forces 13 101 10 [1,3,0,6,7,0,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step70997 : Forces 13 101 10 [1,3,9,6,7,0,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step203641 : Forces 13 101 12 [1,3,0,6,7,9,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step203642 : Forces 13 101 12 [1,3,11,6,7,9,0,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step294368 : Forces 13 101 13 [1,3,0,6,7,9,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294369 : Forces 13 101 13 [1,3,12,6,7,9,11,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step415872 : Forces 13 101 15 [1,3,0,6,7,9,11,12,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415873 : Forces 13 101 15 [1,3,14,6,7,9,11,12,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415874 : Forces 13 101 15 [1,3,0,6,7,9,11,12,5,14,8,2] [] Required := by
  refine collision 3 6 9 11 22 ?_
  decide +kernel

theorem step372634 : Forces 13 101 14 [1,3,0,6,7,9,11,12,5,0,8,2] [] Required := by
  refine splitGap ?_ step415872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294370 : Forces 13 101 13 [1,3,0,6,7,9,11,12,5,0,8,2] [] Required := by
  refine advance 3 5 ?_ step372634
  decide +kernel

theorem step294371 : Forces 13 101 13 [1,3,0,6,7,9,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step203643 : Forces 13 101 12 [1,3,0,6,7,9,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294370⟩, True.intro⟩, step294371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203644 : Forces 13 101 12 [1,3,0,6,7,9,0,11,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203645 : Forces 13 101 12 [1,3,0,6,7,9,0,0,5,11,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step128968 : Forces 13 101 11 [1,3,0,6,7,9,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203643⟩, step203644⟩, True.intro⟩, step203645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70998 : Forces 13 101 10 [1,3,0,6,7,9,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128968
  decide +kernel

theorem step203646 : Forces 13 101 12 [1,3,0,6,7,0,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step203647 : Forces 13 101 12 [1,3,11,6,7,0,9,0,5,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step294372 : Forces 13 101 13 [1,3,0,6,7,11,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294373 : Forces 13 101 13 [1,3,12,6,7,11,9,0,5,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step415875 : Forces 13 101 15 [1,3,0,6,7,11,9,12,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415876 : Forces 13 101 15 [1,3,14,6,7,11,9,12,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415877 : Forces 13 101 15 [1,3,0,6,7,11,9,12,5,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step372635 : Forces 13 101 14 [1,3,0,6,7,11,9,12,5,0,8,2] [] Required := by
  refine splitGap ?_ step415875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294374 : Forces 13 101 13 [1,3,0,6,7,11,9,12,5,0,8,2] [] Required := by
  refine advance 3 5 ?_ step372635
  decide +kernel

theorem step294375 : Forces 13 101 13 [1,3,0,6,7,11,9,0,5,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step203648 : Forces 13 101 12 [1,3,0,6,7,11,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294374⟩, True.intro⟩, step294375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294376 : Forces 13 101 13 [1,3,0,6,7,0,9,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294377 : Forces 13 101 13 [1,3,12,6,7,0,9,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294378 : Forces 13 101 13 [1,3,0,6,7,12,9,11,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294379 : Forces 13 101 13 [1,3,0,6,7,0,9,11,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step203649 : Forces 13 101 12 [1,3,0,6,7,0,9,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294377⟩, True.intro⟩, True.intro⟩, step294378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294380 : Forces 13 101 13 [1,3,0,6,7,0,9,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294381 : Forces 13 101 13 [1,3,12,6,7,0,9,0,5,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step294382 : Forces 13 101 13 [1,3,0,6,7,12,9,0,5,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294383 : Forces 13 101 13 [1,3,0,6,7,0,9,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step203650 : Forces 13 101 12 [1,3,0,6,7,0,9,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294381⟩, True.intro⟩, True.intro⟩, step294382⟩, True.intro⟩, step294383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128969 : Forces 13 101 11 [1,3,0,6,7,0,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step203646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203647⟩, True.intro⟩, True.intro⟩, step203648⟩, True.intro⟩, step203649⟩, True.intro⟩, step203650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70999 : Forces 13 101 10 [1,3,0,6,7,0,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128969
  decide +kernel

theorem step203651 : Forces 13 101 12 [1,3,0,6,7,0,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203652 : Forces 13 101 12 [1,3,11,6,7,0,0,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294384 : Forces 13 101 13 [1,3,0,6,7,11,0,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294385 : Forces 13 101 13 [1,3,12,6,7,11,0,9,5,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step294386 : Forces 13 101 13 [1,3,0,6,7,11,12,9,5,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step437033 : Forces 13 101 16 [1,3,0,6,7,11,0,9,5,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step437034 : Forces 13 101 16 [1,3,15,6,7,11,0,9,5,12,8,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step437035 : Forces 13 101 16 [1,3,0,6,7,11,15,9,5,12,8,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step415878 : Forces 13 101 15 [1,3,0,6,7,11,0,9,5,12,8,2] [] Required := by
  refine splitGap ?_ step437033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372636 : Forces 13 101 14 [1,3,0,6,7,11,0,9,5,12,8,2] [] Required := by
  refine advance 7 9 ?_ step415878
  decide +kernel

theorem step294387 : Forces 13 101 13 [1,3,0,6,7,11,0,9,5,12,8,2] [] Required := by
  refine advance 3 5 ?_ step372636
  decide +kernel

theorem step203653 : Forces 13 101 12 [1,3,0,6,7,11,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294386⟩, True.intro⟩, True.intro⟩, step294387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294388 : Forces 13 101 13 [1,3,0,6,7,0,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294389 : Forces 13 101 13 [1,3,12,6,7,0,11,9,5,0,8,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step294390 : Forces 13 101 13 [1,3,0,6,7,12,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294391 : Forces 13 101 13 [1,3,0,6,7,0,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step203654 : Forces 13 101 12 [1,3,0,6,7,0,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294389⟩, True.intro⟩, True.intro⟩, step294390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203655 : Forces 13 101 12 [1,3,0,6,7,0,0,9,5,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731439882c518828c2)] ?_
  decide +kernel

theorem step128970 : Forces 13 101 11 [1,3,0,6,7,0,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step203651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203652⟩, True.intro⟩, True.intro⟩, step203653⟩, step203654⟩, True.intro⟩, True.intro⟩, step203655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71000 : Forces 13 101 10 [1,3,0,6,7,0,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128970
  decide +kernel

theorem step203656 : Forces 13 101 12 [1,3,0,6,7,0,0,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step203657 : Forces 13 101 12 [1,3,11,6,7,0,0,0,5,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step203658 : Forces 13 101 12 [1,3,0,6,7,11,0,0,5,9,8,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step294392 : Forces 13 101 13 [1,3,0,6,7,0,11,0,5,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294393 : Forces 13 101 13 [1,3,12,6,7,0,11,0,5,9,8,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step294394 : Forces 13 101 13 [1,3,0,6,7,12,11,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294395 : Forces 13 101 13 [1,3,0,6,7,0,11,12,5,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203659 : Forces 13 101 12 [1,3,0,6,7,0,11,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step294392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294393⟩, True.intro⟩, True.intro⟩, step294394⟩, True.intro⟩, step294395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203660 : Forces 13 101 12 [1,3,0,6,7,0,0,11,5,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step128971 : Forces 13 101 11 [1,3,0,6,7,0,0,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step203656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203657⟩, True.intro⟩, True.intro⟩, step203658⟩, step203659⟩, step203660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71001 : Forces 13 101 10 [1,3,0,6,7,0,0,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128971
  decide +kernel

theorem step33089 : Forces 13 101 9 [1,3,0,6,7,0,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step70996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70997⟩, True.intro⟩, True.intro⟩, step70998⟩, step70999⟩, step71000⟩, True.intro⟩, step71001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14645 : Forces 13 101 8 [1,3,0,6,7,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33084⟩, True.intro⟩, True.intro⟩, step33085⟩, step33086⟩, step33087⟩, True.intro⟩, step33088⟩, step33089⟩, True.intro⟩
  decide +kernel

end Pure13L101
