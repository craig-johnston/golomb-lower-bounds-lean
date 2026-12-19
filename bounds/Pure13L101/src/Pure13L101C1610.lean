import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step150282 : Forces 13 101 11 [1,6,9,0,0,4,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step229382 : Forces 13 101 12 [1,6,9,10,0,4,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step229383 : Forces 13 101 12 [1,6,9,10,11,4,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step229384 : Forces 13 101 12 [1,6,9,10,0,4,8,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step390404 : Forces 13 101 14 [1,6,9,10,0,4,8,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390405 : Forces 13 101 14 [1,6,9,10,13,4,8,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step390406 : Forces 13 101 14 [1,6,9,10,0,4,8,13,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step390407 : Forces 13 101 14 [1,6,9,10,0,4,8,0,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323151 : Forces 13 101 13 [1,6,9,10,0,4,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step390404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390405⟩, True.intro⟩, True.intro⟩, step390406⟩, True.intro⟩, step390407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229385 : Forces 13 101 12 [1,6,9,10,0,4,8,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323151
  decide +kernel

theorem step229386 : Forces 13 101 12 [1,6,9,10,0,4,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150283 : Forces 13 101 11 [1,6,9,10,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229383⟩, True.intro⟩, True.intro⟩, step229384⟩, step229385⟩, step229386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150284 : Forces 13 101 11 [1,6,9,0,10,4,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c84202108),(6667,p 0x4c84202108)] ?_
  decide +kernel

theorem step229387 : Forces 13 101 12 [1,6,9,0,0,4,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step390408 : Forces 13 101 14 [1,6,9,11,0,4,8,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step390409 : Forces 13 101 14 [1,6,9,11,13,4,8,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a50)] ?_
  decide +kernel

theorem step426118 : Forces 13 101 15 [1,6,9,11,0,4,8,10,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426119 : Forces 13 101 15 [1,6,9,11,14,4,8,10,13,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step426120 : Forces 13 101 15 [1,6,9,11,0,4,8,10,13,14,3,2] [] Required := by
  refine collision 0 4 8 10 27 ?_
  decide +kernel

theorem step390410 : Forces 13 101 14 [1,6,9,11,0,4,8,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step426118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390411 : Forces 13 101 14 [1,6,9,11,0,4,8,10,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323152 : Forces 13 101 13 [1,6,9,11,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step390408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390410⟩, step390411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229388 : Forces 13 101 12 [1,6,9,11,0,4,8,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323152
  decide +kernel

theorem step229389 : Forces 13 101 12 [1,6,9,0,11,4,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step390412 : Forces 13 101 14 [1,6,9,0,0,4,8,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step390413 : Forces 13 101 14 [1,6,9,13,0,4,8,10,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step426121 : Forces 13 101 15 [1,6,9,0,13,4,8,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426122 : Forces 13 101 15 [1,6,9,14,13,4,8,10,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step426123 : Forces 13 101 15 [1,6,9,0,13,4,8,10,11,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step390414 : Forces 13 101 14 [1,6,9,0,13,4,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step426121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390415 : Forces 13 101 14 [1,6,9,0,0,4,8,10,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323153 : Forces 13 101 13 [1,6,9,0,0,4,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step390412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390413⟩, step390414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229390 : Forces 13 101 12 [1,6,9,0,0,4,8,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323153
  decide +kernel

theorem step229391 : Forces 13 101 12 [1,6,9,0,0,4,8,10,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150285 : Forces 13 101 11 [1,6,9,0,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229388⟩, step229389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229390⟩, step229391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229392 : Forces 13 101 12 [1,6,9,0,0,4,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step390416 : Forces 13 101 14 [1,6,9,11,0,4,8,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426124 : Forces 13 101 15 [1,6,9,11,13,4,8,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426125 : Forces 13 101 15 [1,6,9,11,13,4,8,14,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step426126 : Forces 13 101 15 [1,6,9,11,13,4,8,0,10,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step390417 : Forces 13 101 14 [1,6,9,11,13,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426125⟩, True.intro⟩, step426126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426127 : Forces 13 101 15 [1,6,9,11,0,4,8,13,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426128 : Forces 13 101 15 [1,6,9,11,14,4,8,13,10,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step426129 : Forces 13 101 15 [1,6,9,11,0,4,8,13,10,14,3,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step390418 : Forces 13 101 14 [1,6,9,11,0,4,8,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step426127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390419 : Forces 13 101 14 [1,6,9,11,0,4,8,0,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323154 : Forces 13 101 13 [1,6,9,11,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step390416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390417⟩, True.intro⟩, True.intro⟩, step390418⟩, True.intro⟩, step390419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229393 : Forces 13 101 12 [1,6,9,11,0,4,8,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323154
  decide +kernel

theorem step229394 : Forces 13 101 12 [1,6,9,0,11,4,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step390420 : Forces 13 101 14 [1,6,9,0,0,4,8,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step390421 : Forces 13 101 14 [1,6,9,13,0,4,8,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step426130 : Forces 13 101 15 [1,6,9,0,13,4,8,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426131 : Forces 13 101 15 [1,6,9,14,13,4,8,11,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step426132 : Forces 13 101 15 [1,6,9,0,13,4,8,11,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390422 : Forces 13 101 14 [1,6,9,0,13,4,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step426130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390423 : Forces 13 101 14 [1,6,9,0,0,4,8,11,10,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step323155 : Forces 13 101 13 [1,6,9,0,0,4,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step390420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390421⟩, step390422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229395 : Forces 13 101 12 [1,6,9,0,0,4,8,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323155
  decide +kernel

theorem step229396 : Forces 13 101 12 [1,6,9,0,0,4,8,0,10,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150286 : Forces 13 101 11 [1,6,9,0,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229393⟩, step229394⟩, True.intro⟩, True.intro⟩, step229395⟩, True.intro⟩, step229396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150287 : Forces 13 101 11 [1,6,9,0,0,4,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88041 : Forces 13 101 10 [1,6,9,0,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150283⟩, step150284⟩, True.intro⟩, True.intro⟩, step150285⟩, step150286⟩, step150287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150288 : Forces 13 101 11 [1,6,0,9,0,4,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step229397 : Forces 13 101 12 [1,6,10,9,0,4,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step229398 : Forces 13 101 12 [1,6,10,9,11,4,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step229399 : Forces 13 101 12 [1,6,10,9,0,4,8,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step390424 : Forces 13 101 14 [1,6,10,9,0,4,8,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390425 : Forces 13 101 14 [1,6,10,9,13,4,8,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step390426 : Forces 13 101 14 [1,6,10,9,0,4,8,13,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step390427 : Forces 13 101 14 [1,6,10,9,0,4,8,0,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step323156 : Forces 13 101 13 [1,6,10,9,0,4,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step390424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390425⟩, True.intro⟩, True.intro⟩, step390426⟩, True.intro⟩, step390427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229400 : Forces 13 101 12 [1,6,10,9,0,4,8,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323156
  decide +kernel

theorem step229401 : Forces 13 101 12 [1,6,10,9,0,4,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150289 : Forces 13 101 11 [1,6,10,9,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229398⟩, True.intro⟩, True.intro⟩, step229399⟩, step229400⟩, step229401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229402 : Forces 13 101 12 [1,6,0,9,10,4,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229403 : Forces 13 101 12 [1,6,11,9,10,4,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step229404 : Forces 13 101 12 [1,6,0,9,10,4,8,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step390428 : Forces 13 101 14 [1,6,0,9,10,4,8,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390429 : Forces 13 101 14 [1,6,13,9,10,4,8,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step442194 : Forces 13 101 16 [1,6,0,9,10,4,8,13,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442195 : Forces 13 101 16 [1,6,15,9,10,4,8,13,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step442196 : Forces 13 101 16 [1,6,0,9,10,4,8,13,11,15,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step426133 : Forces 13 101 15 [1,6,0,9,10,4,8,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step442194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390430 : Forces 13 101 14 [1,6,0,9,10,4,8,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426133
  decide +kernel

theorem step442197 : Forces 13 101 16 [1,6,0,9,10,4,8,0,11,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step442198 : Forces 13 101 16 [1,6,15,9,10,4,8,0,11,13,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step442199 : Forces 13 101 16 [1,6,0,9,10,4,8,15,11,13,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step426134 : Forces 13 101 15 [1,6,0,9,10,4,8,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step442197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390431 : Forces 13 101 14 [1,6,0,9,10,4,8,0,11,13,3,2] [] Required := by
  refine advance 4 6 ?_ step426134
  decide +kernel

theorem step323157 : Forces 13 101 13 [1,6,0,9,10,4,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step390428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390430⟩, True.intro⟩, step390431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229405 : Forces 13 101 12 [1,6,0,9,10,4,8,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323157
  decide +kernel

theorem step229406 : Forces 13 101 12 [1,6,0,9,10,4,8,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150290 : Forces 13 101 11 [1,6,0,9,10,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229404⟩, step229405⟩, step229406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229407 : Forces 13 101 12 [1,6,0,9,0,4,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229408 : Forces 13 101 12 [1,6,11,9,0,4,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step390432 : Forces 13 101 14 [1,6,0,9,11,4,8,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step390433 : Forces 13 101 14 [1,6,13,9,11,4,8,10,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step390434 : Forces 13 101 14 [1,6,0,9,11,4,8,10,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390435 : Forces 13 101 14 [1,6,0,9,11,4,8,10,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323158 : Forces 13 101 13 [1,6,0,9,11,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step390432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390434⟩, step390435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229409 : Forces 13 101 12 [1,6,0,9,11,4,8,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323158
  decide +kernel

theorem step390436 : Forces 13 101 14 [1,6,0,9,0,4,8,10,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390437 : Forces 13 101 14 [1,6,13,9,0,4,8,10,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step390438 : Forces 13 101 14 [1,6,0,9,13,4,8,10,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step390439 : Forces 13 101 14 [1,6,0,9,0,4,8,10,11,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step323159 : Forces 13 101 13 [1,6,0,9,0,4,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step390436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390437⟩, True.intro⟩, step390438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229410 : Forces 13 101 12 [1,6,0,9,0,4,8,10,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323159
  decide +kernel

theorem step390440 : Forces 13 101 14 [1,6,0,9,0,4,8,10,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step390441 : Forces 13 101 14 [1,6,13,9,0,4,8,10,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step390442 : Forces 13 101 14 [1,6,0,9,13,4,8,10,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step442200 : Forces 13 101 16 [1,6,0,9,0,4,8,10,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442201 : Forces 13 101 16 [1,6,15,9,0,4,8,10,13,11,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step442202 : Forces 13 101 16 [1,6,0,9,15,4,8,10,13,11,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step426135 : Forces 13 101 15 [1,6,0,9,0,4,8,10,13,11,3,2] [] Required := by
  refine splitGap ?_ step442200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442201⟩, True.intro⟩, step442202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390443 : Forces 13 101 14 [1,6,0,9,0,4,8,10,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426135
  decide +kernel

theorem step323160 : Forces 13 101 13 [1,6,0,9,0,4,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step390440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390441⟩, True.intro⟩, step390442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229411 : Forces 13 101 12 [1,6,0,9,0,4,8,10,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step323160
  decide +kernel

theorem step150291 : Forces 13 101 11 [1,6,0,9,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229408⟩, True.intro⟩, step229409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229410⟩, step229411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229412 : Forces 13 101 12 [1,6,0,9,0,4,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step390444 : Forces 13 101 14 [1,6,11,9,0,4,8,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390445 : Forces 13 101 14 [1,6,11,9,13,4,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step426136 : Forces 13 101 15 [1,6,11,9,0,4,8,13,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step426137 : Forces 13 101 15 [1,6,11,9,14,4,8,13,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step426138 : Forces 13 101 15 [1,6,11,9,0,4,8,13,10,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step390446 : Forces 13 101 14 [1,6,11,9,0,4,8,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step426136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390447 : Forces 13 101 14 [1,6,11,9,0,4,8,0,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323161 : Forces 13 101 13 [1,6,11,9,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step390444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390445⟩, True.intro⟩, True.intro⟩, step390446⟩, True.intro⟩, step390447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229413 : Forces 13 101 12 [1,6,11,9,0,4,8,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323161
  decide +kernel

theorem step390448 : Forces 13 101 14 [1,6,0,9,11,4,8,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390449 : Forces 13 101 14 [1,6,13,9,11,4,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step390450 : Forces 13 101 14 [1,6,0,9,11,4,8,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390451 : Forces 13 101 14 [1,6,0,9,11,4,8,0,10,13,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step323162 : Forces 13 101 13 [1,6,0,9,11,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step390448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390450⟩, True.intro⟩, step390451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229414 : Forces 13 101 12 [1,6,0,9,11,4,8,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323162
  decide +kernel

theorem step390452 : Forces 13 101 14 [1,6,0,9,0,4,8,11,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390453 : Forces 13 101 14 [1,6,13,9,0,4,8,11,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step426139 : Forces 13 101 15 [1,6,0,9,13,4,8,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426140 : Forces 13 101 15 [1,6,14,9,13,4,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step426141 : Forces 13 101 15 [1,6,0,9,13,4,8,11,10,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step390454 : Forces 13 101 14 [1,6,0,9,13,4,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step426139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390455 : Forces 13 101 14 [1,6,0,9,0,4,8,11,10,13,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step323163 : Forces 13 101 13 [1,6,0,9,0,4,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step390452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390453⟩, True.intro⟩, step390454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229415 : Forces 13 101 12 [1,6,0,9,0,4,8,11,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323163
  decide +kernel

theorem step390456 : Forces 13 101 14 [1,6,0,9,0,4,8,0,10,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step442203 : Forces 13 101 16 [1,6,13,9,0,4,8,0,10,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step442204 : Forces 13 101 16 [1,6,13,9,15,4,8,0,10,11,3,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step450360 : Forces 13 101 18 [1,6,13,9,0,4,8,15,10,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x111ca40a51852882942),(1,p 0x1e3148),(1,p 0x1a2948)] ?_
  decide +kernel

theorem step450361 : Forces 13 101 18 [1,6,13,9,17,4,8,15,10,11,3,2] [] Required := by
  refine collision 3 5 8 12 26 ?_
  decide +kernel

theorem step448616 : Forces 13 101 17 [1,6,13,9,0,4,8,15,10,11,3,2] [] Required := by
  refine splitGap ?_ step450360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442205 : Forces 13 101 16 [1,6,13,9,0,4,8,15,10,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448616
  decide +kernel

theorem step426142 : Forces 13 101 15 [1,6,13,9,0,4,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step442203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442204⟩, True.intro⟩, True.intro⟩, step442205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390457 : Forces 13 101 14 [1,6,13,9,0,4,8,0,10,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426142
  decide +kernel

theorem step390458 : Forces 13 101 14 [1,6,0,9,13,4,8,0,10,11,3,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step390459 : Forces 13 101 14 [1,6,0,9,0,4,8,13,10,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step323164 : Forces 13 101 13 [1,6,0,9,0,4,8,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step390456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390457⟩, True.intro⟩, step390458⟩, True.intro⟩, True.intro⟩, step390459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229416 : Forces 13 101 12 [1,6,0,9,0,4,8,0,10,11,3,2] [] Required := by
  refine advance 5 7 ?_ step323164
  decide +kernel

theorem step150292 : Forces 13 101 11 [1,6,0,9,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229413⟩, True.intro⟩, step229414⟩, True.intro⟩, True.intro⟩, step229415⟩, True.intro⟩, step229416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150293 : Forces 13 101 11 [1,6,0,9,0,4,8,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x990840529418c6)] ?_
  decide +kernel

theorem step88042 : Forces 13 101 10 [1,6,0,9,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150289⟩, True.intro⟩, step150290⟩, True.intro⟩, True.intro⟩, step150291⟩, step150292⟩, step150293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150294 : Forces 13 101 11 [1,6,0,0,9,4,8,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step150295 : Forces 13 101 11 [1,6,10,0,9,4,8,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step229417 : Forces 13 101 12 [1,6,0,10,9,4,8,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step229418 : Forces 13 101 12 [1,6,11,10,9,4,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step229419 : Forces 13 101 12 [1,6,0,10,9,4,8,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step426143 : Forces 13 101 15 [1,6,0,10,9,4,8,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426144 : Forces 13 101 15 [1,6,14,10,9,4,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step442206 : Forces 13 101 16 [1,6,0,10,9,4,8,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442207 : Forces 13 101 16 [1,6,15,10,9,4,8,14,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step442208 : Forces 13 101 16 [1,6,0,10,9,4,8,14,11,15,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step426145 : Forces 13 101 15 [1,6,0,10,9,4,8,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step442206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426146 : Forces 13 101 15 [1,6,0,10,9,4,8,0,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step390460 : Forces 13 101 14 [1,6,0,10,9,4,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step426143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426145⟩, True.intro⟩, step426146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323165 : Forces 13 101 13 [1,6,0,10,9,4,8,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390460
  decide +kernel

theorem step229420 : Forces 13 101 12 [1,6,0,10,9,4,8,0,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323165
  decide +kernel

theorem step229421 : Forces 13 101 12 [1,6,0,10,9,4,8,0,0,11,3,2] [] Required := by
  refine priced 9998 [(833,p 0x329928388418420a34518828c2),(1667,p 0x4c842018c6),(3333,p 0x264210)] ?_
  decide +kernel

theorem step150296 : Forces 13 101 11 [1,6,0,10,9,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step229417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229419⟩, step229420⟩, step229421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229422 : Forces 13 101 12 [1,6,0,0,9,4,8,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step229423 : Forces 13 101 12 [1,6,11,0,9,4,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step426147 : Forces 13 101 15 [1,6,0,11,9,4,8,10,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step426148 : Forces 13 101 15 [1,6,14,11,9,4,8,10,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step426149 : Forces 13 101 15 [1,6,0,11,9,4,8,10,14,0,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step426150 : Forces 13 101 15 [1,6,0,11,9,4,8,10,0,14,3,2] [] Required := by
  refine priced 3 [(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step390461 : Forces 13 101 14 [1,6,0,11,9,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step426147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426149⟩, step426150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323166 : Forces 13 101 13 [1,6,0,11,9,4,8,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390461
  decide +kernel

theorem step229424 : Forces 13 101 12 [1,6,0,11,9,4,8,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323166
  decide +kernel

theorem step229425 : Forces 13 101 12 [1,6,0,0,9,4,8,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step229426 : Forces 13 101 12 [1,6,0,0,9,4,8,10,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x25291618c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step150297 : Forces 13 101 11 [1,6,0,0,9,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step229422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229423⟩, step229424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229425⟩, step229426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229427 : Forces 13 101 12 [1,6,0,0,9,4,8,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step426151 : Forces 13 101 15 [1,6,11,0,9,4,8,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442209 : Forces 13 101 16 [1,6,11,14,9,4,8,0,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442210 : Forces 13 101 16 [1,6,11,14,9,4,8,15,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step442211 : Forces 13 101 16 [1,6,11,14,9,4,8,0,10,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step426152 : Forces 13 101 15 [1,6,11,14,9,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step442209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442210⟩, True.intro⟩, step442211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442212 : Forces 13 101 16 [1,6,11,0,9,4,8,14,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442213 : Forces 13 101 16 [1,6,11,15,9,4,8,14,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step442214 : Forces 13 101 16 [1,6,11,0,9,4,8,14,10,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step426153 : Forces 13 101 15 [1,6,11,0,9,4,8,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step442212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426154 : Forces 13 101 15 [1,6,11,0,9,4,8,0,10,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step390462 : Forces 13 101 14 [1,6,11,0,9,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426153⟩, True.intro⟩, step426154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323167 : Forces 13 101 13 [1,6,11,0,9,4,8,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390462
  decide +kernel

theorem step229428 : Forces 13 101 12 [1,6,11,0,9,4,8,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323167
  decide +kernel

theorem step426155 : Forces 13 101 15 [1,6,0,11,9,4,8,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step426156 : Forces 13 101 15 [1,6,14,11,9,4,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step426157 : Forces 13 101 15 [1,6,0,11,9,4,8,14,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step426158 : Forces 13 101 15 [1,6,0,11,9,4,8,0,10,14,3,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step390463 : Forces 13 101 14 [1,6,0,11,9,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step426155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426157⟩, True.intro⟩, step426158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323168 : Forces 13 101 13 [1,6,0,11,9,4,8,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step390463
  decide +kernel

theorem step229429 : Forces 13 101 12 [1,6,0,11,9,4,8,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323168
  decide +kernel

theorem step229430 : Forces 13 101 12 [1,6,0,0,9,4,8,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step229431 : Forces 13 101 12 [1,6,0,0,9,4,8,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step150298 : Forces 13 101 11 [1,6,0,0,9,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step229427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229428⟩, step229429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229430⟩, True.intro⟩, step229431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150299 : Forces 13 101 11 [1,6,0,0,9,4,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88043 : Forces 13 101 10 [1,6,0,0,9,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150295⟩, step150296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150297⟩, step150298⟩, step150299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150300 : Forces 13 101 11 [1,6,0,0,0,4,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step150301 : Forces 13 101 11 [1,6,10,0,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step229432 : Forces 13 101 12 [1,6,0,10,0,4,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step229433 : Forces 13 101 12 [1,6,11,10,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step229434 : Forces 13 101 12 [1,6,0,10,11,4,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step390464 : Forces 13 101 14 [1,6,0,10,0,4,8,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390465 : Forces 13 101 14 [1,6,13,10,0,4,8,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step390466 : Forces 13 101 14 [1,6,0,10,13,4,8,9,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step426159 : Forces 13 101 15 [1,6,0,10,0,4,8,9,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426160 : Forces 13 101 15 [1,6,14,10,0,4,8,9,11,13,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step426161 : Forces 13 101 15 [1,6,0,10,14,4,8,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step390467 : Forces 13 101 14 [1,6,0,10,0,4,8,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step426159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426160⟩, True.intro⟩, step426161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323169 : Forces 13 101 13 [1,6,0,10,0,4,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390465⟩, True.intro⟩, step390466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229435 : Forces 13 101 12 [1,6,0,10,0,4,8,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323169
  decide +kernel

theorem step390468 : Forces 13 101 14 [1,6,0,10,0,4,8,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step442215 : Forces 13 101 16 [1,6,13,10,0,4,8,9,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442216 : Forces 13 101 16 [1,6,13,10,15,4,8,9,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step442217 : Forces 13 101 16 [1,6,13,10,0,4,8,9,15,11,3,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step426162 : Forces 13 101 15 [1,6,13,10,0,4,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step442215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390469 : Forces 13 101 14 [1,6,13,10,0,4,8,9,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426162
  decide +kernel

theorem step390470 : Forces 13 101 14 [1,6,0,10,13,4,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step442218 : Forces 13 101 16 [1,6,0,10,0,4,8,9,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step442219 : Forces 13 101 16 [1,6,15,10,0,4,8,9,13,11,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step442220 : Forces 13 101 16 [1,6,0,10,15,4,8,9,13,11,3,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step426163 : Forces 13 101 15 [1,6,0,10,0,4,8,9,13,11,3,2] [] Required := by
  refine splitGap ?_ step442218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442219⟩, True.intro⟩, step442220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390471 : Forces 13 101 14 [1,6,0,10,0,4,8,9,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step426163
  decide +kernel

theorem step323170 : Forces 13 101 13 [1,6,0,10,0,4,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step390468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390469⟩, True.intro⟩, step390470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229436 : Forces 13 101 12 [1,6,0,10,0,4,8,9,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step323170
  decide +kernel

theorem step150302 : Forces 13 101 11 [1,6,0,10,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229433⟩, True.intro⟩, step229434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229435⟩, step229436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229437 : Forces 13 101 12 [1,6,0,0,10,4,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step229438 : Forces 13 101 12 [1,6,11,0,10,4,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step229439 : Forces 13 101 12 [1,6,0,11,10,4,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step390472 : Forces 13 101 14 [1,6,0,0,10,4,8,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390473 : Forces 13 101 14 [1,6,13,0,10,4,8,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step442221 : Forces 13 101 16 [1,6,0,13,10,4,8,9,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442222 : Forces 13 101 16 [1,6,15,13,10,4,8,9,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step442223 : Forces 13 101 16 [1,6,0,13,10,4,8,9,11,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step426164 : Forces 13 101 15 [1,6,0,13,10,4,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step442221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390474 : Forces 13 101 14 [1,6,0,13,10,4,8,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426164
  decide +kernel

theorem step390475 : Forces 13 101 14 [1,6,0,0,10,4,8,9,11,13,3,2] [] Required := by
  refine priced 4 [(1,p 0xb1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step323171 : Forces 13 101 13 [1,6,0,0,10,4,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step390472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390473⟩, step390474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229440 : Forces 13 101 12 [1,6,0,0,10,4,8,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323171
  decide +kernel

theorem step229441 : Forces 13 101 12 [1,6,0,0,10,4,8,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150303 : Forces 13 101 11 [1,6,0,0,10,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step229437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229438⟩, step229439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229440⟩, step229441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229442 : Forces 13 101 12 [1,6,0,0,0,4,8,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step229443 : Forces 13 101 12 [1,6,11,0,0,4,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step390476 : Forces 13 101 14 [1,6,0,11,0,4,8,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390477 : Forces 13 101 14 [1,6,13,11,0,4,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step390478 : Forces 13 101 14 [1,6,0,11,13,4,8,9,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step426165 : Forces 13 101 15 [1,6,0,11,0,4,8,9,10,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426166 : Forces 13 101 15 [1,6,14,11,0,4,8,9,10,13,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step426167 : Forces 13 101 15 [1,6,0,11,14,4,8,9,10,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step390479 : Forces 13 101 14 [1,6,0,11,0,4,8,9,10,13,3,2] [] Required := by
  refine splitGap ?_ step426165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426166⟩, True.intro⟩, step426167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323172 : Forces 13 101 13 [1,6,0,11,0,4,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step390476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390477⟩, True.intro⟩, step390478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229444 : Forces 13 101 12 [1,6,0,11,0,4,8,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323172
  decide +kernel

theorem step390480 : Forces 13 101 14 [1,6,0,0,11,4,8,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390481 : Forces 13 101 14 [1,6,13,0,11,4,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step426168 : Forces 13 101 15 [1,6,0,13,11,4,8,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step426169 : Forces 13 101 15 [1,6,14,13,11,4,8,9,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step426170 : Forces 13 101 15 [1,6,0,13,11,4,8,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step390482 : Forces 13 101 14 [1,6,0,13,11,4,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step426168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390483 : Forces 13 101 14 [1,6,0,0,11,4,8,9,10,13,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step323173 : Forces 13 101 13 [1,6,0,0,11,4,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step390480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390481⟩, step390482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229445 : Forces 13 101 12 [1,6,0,0,11,4,8,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step323173
  decide +kernel

theorem step229446 : Forces 13 101 12 [1,6,0,0,0,4,8,9,10,11,3,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step150304 : Forces 13 101 11 [1,6,0,0,0,4,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step229442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229443⟩, step229444⟩, step229445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150305 : Forces 13 101 11 [1,6,0,0,0,4,8,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step88044 : Forces 13 101 10 [1,6,0,0,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150301⟩, step150302⟩, step150303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150304⟩, step150305⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
