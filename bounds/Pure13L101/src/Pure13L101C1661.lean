import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89137 : Forces 13 101 10 [1,7,0,0,0,6,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step231801 : Forces 13 101 12 [1,7,9,0,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062278a41852082902),(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d321071a2908)] ?_
  decide +kernel

theorem step326311 : Forces 13 101 13 [1,7,9,11,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step392444 : Forces 13 101 14 [1,7,9,11,12,6,4,0,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step392445 : Forces 13 101 14 [1,7,9,11,12,6,4,13,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step427274 : Forces 13 101 15 [1,7,9,11,12,6,4,0,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427275 : Forces 13 101 15 [1,7,9,11,12,6,4,14,13,0,3,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step427276 : Forces 13 101 15 [1,7,9,11,12,6,4,0,13,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step392446 : Forces 13 101 14 [1,7,9,11,12,6,4,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step427274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427275⟩, True.intro⟩, step427276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392447 : Forces 13 101 14 [1,7,9,11,12,6,4,0,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326312 : Forces 13 101 13 [1,7,9,11,12,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step392444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392445⟩, step392446⟩, step392447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326313 : Forces 13 101 13 [1,7,9,11,0,6,4,12,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step392448 : Forces 13 101 14 [1,7,9,11,0,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step427277 : Forces 13 101 15 [1,7,9,11,13,6,4,0,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427278 : Forces 13 101 15 [1,7,9,11,13,6,4,14,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step427279 : Forces 13 101 15 [1,7,9,11,13,6,4,0,12,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392449 : Forces 13 101 14 [1,7,9,11,13,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step427277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427278⟩, True.intro⟩, step427279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392450 : Forces 13 101 14 [1,7,9,11,0,6,4,13,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step392451 : Forces 13 101 14 [1,7,9,11,0,6,4,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326314 : Forces 13 101 13 [1,7,9,11,0,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392449⟩, True.intro⟩, True.intro⟩, step392450⟩, True.intro⟩, step392451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326315 : Forces 13 101 13 [1,7,9,11,0,6,4,0,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231802 : Forces 13 101 12 [1,7,9,11,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326312⟩, True.intro⟩, True.intro⟩, step326313⟩, step326314⟩, step326315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231803 : Forces 13 101 12 [1,7,9,0,11,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step326316 : Forces 13 101 13 [1,7,9,0,0,6,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step326317 : Forces 13 101 13 [1,7,9,12,0,6,4,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step326318 : Forces 13 101 13 [1,7,9,0,12,6,4,11,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step392452 : Forces 13 101 14 [1,7,9,0,0,6,4,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step427280 : Forces 13 101 15 [1,7,9,13,0,6,4,11,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427281 : Forces 13 101 15 [1,7,9,13,14,6,4,11,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step427282 : Forces 13 101 15 [1,7,9,13,0,6,4,11,12,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step392453 : Forces 13 101 14 [1,7,9,13,0,6,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step427280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392454 : Forces 13 101 14 [1,7,9,0,13,6,4,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step392455 : Forces 13 101 14 [1,7,9,0,0,6,4,11,12,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326319 : Forces 13 101 13 [1,7,9,0,0,6,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step392452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392453⟩, step392454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326320 : Forces 13 101 13 [1,7,9,0,0,6,4,11,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231804 : Forces 13 101 12 [1,7,9,0,0,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step326316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326317⟩, step326318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326319⟩, step326320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326321 : Forces 13 101 13 [1,7,9,0,0,6,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392456 : Forces 13 101 14 [1,7,9,12,0,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step427283 : Forces 13 101 15 [1,7,9,12,13,6,4,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427284 : Forces 13 101 15 [1,7,9,12,13,6,4,14,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step427285 : Forces 13 101 15 [1,7,9,12,13,6,4,0,11,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392457 : Forces 13 101 14 [1,7,9,12,13,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step427283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427284⟩, True.intro⟩, step427285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392458 : Forces 13 101 14 [1,7,9,12,0,6,4,13,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step392459 : Forces 13 101 14 [1,7,9,12,0,6,4,0,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326322 : Forces 13 101 13 [1,7,9,12,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392457⟩, True.intro⟩, True.intro⟩, step392458⟩, True.intro⟩, step392459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392460 : Forces 13 101 14 [1,7,9,0,12,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step392461 : Forces 13 101 14 [1,7,9,13,12,6,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step392462 : Forces 13 101 14 [1,7,9,0,12,6,4,13,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step392463 : Forces 13 101 14 [1,7,9,0,12,6,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326323 : Forces 13 101 13 [1,7,9,0,12,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392462⟩, True.intro⟩, step392463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326324 : Forces 13 101 13 [1,7,9,0,0,6,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step326325 : Forces 13 101 13 [1,7,9,0,0,6,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231805 : Forces 13 101 12 [1,7,9,0,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326322⟩, step326323⟩, True.intro⟩, True.intro⟩, step326324⟩, True.intro⟩, step326325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231806 : Forces 13 101 12 [1,7,9,0,0,6,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151781 : Forces 13 101 11 [1,7,9,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231802⟩, step231803⟩, True.intro⟩, True.intro⟩, step231804⟩, step231805⟩, step231806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89138 : Forces 13 101 10 [1,7,9,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151781
  decide +kernel

theorem step231807 : Forces 13 101 12 [1,7,0,9,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step326326 : Forces 13 101 13 [1,7,11,9,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step326327 : Forces 13 101 13 [1,7,11,9,12,6,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step392464 : Forces 13 101 14 [1,7,11,9,0,6,4,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step392465 : Forces 13 101 14 [1,7,11,9,13,6,4,12,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step427286 : Forces 13 101 15 [1,7,11,9,0,6,4,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427287 : Forces 13 101 15 [1,7,11,9,14,6,4,12,13,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step427288 : Forces 13 101 15 [1,7,11,9,0,6,4,12,13,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step392466 : Forces 13 101 14 [1,7,11,9,0,6,4,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step427286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392467 : Forces 13 101 14 [1,7,11,9,0,6,4,12,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326328 : Forces 13 101 13 [1,7,11,9,0,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step392464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392466⟩, step392467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392468 : Forces 13 101 14 [1,7,11,9,0,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392469 : Forces 13 101 14 [1,7,11,9,13,6,4,0,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step427289 : Forces 13 101 15 [1,7,11,9,0,6,4,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427290 : Forces 13 101 15 [1,7,11,9,14,6,4,13,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step427291 : Forces 13 101 15 [1,7,11,9,0,6,4,13,12,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step392470 : Forces 13 101 14 [1,7,11,9,0,6,4,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step427289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392471 : Forces 13 101 14 [1,7,11,9,0,6,4,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326329 : Forces 13 101 13 [1,7,11,9,0,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392469⟩, True.intro⟩, True.intro⟩, step392470⟩, True.intro⟩, step392471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392472 : Forces 13 101 14 [1,7,11,9,0,6,4,0,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step392473 : Forces 13 101 14 [1,7,11,9,13,6,4,0,0,12,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step392474 : Forces 13 101 14 [1,7,11,9,0,6,4,13,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step392475 : Forces 13 101 14 [1,7,11,9,0,6,4,0,13,12,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step326330 : Forces 13 101 13 [1,7,11,9,0,6,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step392472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392473⟩, True.intro⟩, True.intro⟩, step392474⟩, step392475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231808 : Forces 13 101 12 [1,7,11,9,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326327⟩, True.intro⟩, True.intro⟩, step326328⟩, step326329⟩, step326330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326331 : Forces 13 101 13 [1,7,0,9,11,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step326332 : Forces 13 101 13 [1,7,12,9,11,6,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step392476 : Forces 13 101 14 [1,7,0,9,11,6,4,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392477 : Forces 13 101 14 [1,7,13,9,11,6,4,12,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step427292 : Forces 13 101 15 [1,7,0,9,11,6,4,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427293 : Forces 13 101 15 [1,7,14,9,11,6,4,12,13,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step427294 : Forces 13 101 15 [1,7,0,9,11,6,4,12,13,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step392478 : Forces 13 101 14 [1,7,0,9,11,6,4,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step427292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392479 : Forces 13 101 14 [1,7,0,9,11,6,4,12,0,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326333 : Forces 13 101 13 [1,7,0,9,11,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step392476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392478⟩, step392479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392480 : Forces 13 101 14 [1,7,0,9,11,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392481 : Forces 13 101 14 [1,7,13,9,11,6,4,0,12,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step392482 : Forces 13 101 14 [1,7,0,9,11,6,4,13,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step392483 : Forces 13 101 14 [1,7,0,9,11,6,4,0,12,13,3,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step326334 : Forces 13 101 13 [1,7,0,9,11,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392482⟩, True.intro⟩, step392483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326335 : Forces 13 101 13 [1,7,0,9,11,6,4,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231809 : Forces 13 101 12 [1,7,0,9,11,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326333⟩, step326334⟩, step326335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326336 : Forces 13 101 13 [1,7,0,9,0,6,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step326337 : Forces 13 101 13 [1,7,12,9,0,6,4,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step326338 : Forces 13 101 13 [1,7,0,9,12,6,4,11,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step392484 : Forces 13 101 14 [1,7,0,9,0,6,4,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392485 : Forces 13 101 14 [1,7,13,9,0,6,4,11,12,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392486 : Forces 13 101 14 [1,7,0,9,13,6,4,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step427295 : Forces 13 101 15 [1,7,0,9,0,6,4,11,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step427296 : Forces 13 101 15 [1,7,14,9,0,6,4,11,12,13,3,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step427297 : Forces 13 101 15 [1,7,0,9,14,6,4,11,12,13,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step392487 : Forces 13 101 14 [1,7,0,9,0,6,4,11,12,13,3,2] [] Required := by
  refine splitGap ?_ step427295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427296⟩, True.intro⟩, step427297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326339 : Forces 13 101 13 [1,7,0,9,0,6,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step392484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392485⟩, True.intro⟩, step392486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326340 : Forces 13 101 13 [1,7,0,9,0,6,4,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231810 : Forces 13 101 12 [1,7,0,9,0,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step326336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326337⟩, True.intro⟩, step326338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326339⟩, step326340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326341 : Forces 13 101 13 [1,7,0,9,0,6,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392488 : Forces 13 101 14 [1,7,12,9,0,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392489 : Forces 13 101 14 [1,7,12,9,13,6,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step392490 : Forces 13 101 14 [1,7,12,9,0,6,4,13,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step392491 : Forces 13 101 14 [1,7,12,9,0,6,4,0,11,13,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step326342 : Forces 13 101 13 [1,7,12,9,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392489⟩, True.intro⟩, True.intro⟩, step392490⟩, True.intro⟩, step392491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392492 : Forces 13 101 14 [1,7,0,9,12,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392493 : Forces 13 101 14 [1,7,13,9,12,6,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step427298 : Forces 13 101 15 [1,7,0,9,12,6,4,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427299 : Forces 13 101 15 [1,7,14,9,12,6,4,13,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step427300 : Forces 13 101 15 [1,7,0,9,12,6,4,13,11,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step392494 : Forces 13 101 14 [1,7,0,9,12,6,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step427298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392495 : Forces 13 101 14 [1,7,0,9,12,6,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326343 : Forces 13 101 13 [1,7,0,9,12,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392494⟩, True.intro⟩, step392495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392496 : Forces 13 101 14 [1,7,0,9,0,6,4,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392497 : Forces 13 101 14 [1,7,13,9,0,6,4,12,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step392498 : Forces 13 101 14 [1,7,0,9,13,6,4,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step392499 : Forces 13 101 14 [1,7,0,9,0,6,4,12,11,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326344 : Forces 13 101 13 [1,7,0,9,0,6,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step392496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392497⟩, True.intro⟩, step392498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392500 : Forces 13 101 14 [1,7,0,9,0,6,4,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step427301 : Forces 13 101 15 [1,7,13,9,0,6,4,0,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step427302 : Forces 13 101 15 [1,7,13,9,14,6,4,0,11,12,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step427303 : Forces 13 101 15 [1,7,13,9,0,6,4,14,11,12,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step392501 : Forces 13 101 14 [1,7,13,9,0,6,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step427301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427302⟩, True.intro⟩, True.intro⟩, step427303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392502 : Forces 13 101 14 [1,7,0,9,13,6,4,0,11,12,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step392503 : Forces 13 101 14 [1,7,0,9,0,6,4,13,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step326345 : Forces 13 101 13 [1,7,0,9,0,6,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step392500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392501⟩, True.intro⟩, step392502⟩, True.intro⟩, True.intro⟩, step392503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231811 : Forces 13 101 12 [1,7,0,9,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326342⟩, True.intro⟩, step326343⟩, True.intro⟩, True.intro⟩, step326344⟩, True.intro⟩, step326345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326346 : Forces 13 101 13 [1,7,0,9,0,6,4,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step392504 : Forces 13 101 14 [1,7,12,9,0,6,4,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step392505 : Forces 13 101 14 [1,7,12,9,13,6,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step392506 : Forces 13 101 14 [1,7,12,9,0,6,4,13,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step392507 : Forces 13 101 14 [1,7,12,9,0,6,4,0,13,11,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step326347 : Forces 13 101 13 [1,7,12,9,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step392504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392505⟩, True.intro⟩, True.intro⟩, step392506⟩, step392507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392508 : Forces 13 101 14 [1,7,0,9,12,6,4,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step392509 : Forces 13 101 14 [1,7,13,9,12,6,4,0,0,11,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step392510 : Forces 13 101 14 [1,7,0,9,12,6,4,13,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step392511 : Forces 13 101 14 [1,7,0,9,12,6,4,0,13,11,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step326348 : Forces 13 101 13 [1,7,0,9,12,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step392508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392510⟩, step392511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326349 : Forces 13 101 13 [1,7,0,9,0,6,4,12,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step392512 : Forces 13 101 14 [1,7,0,9,0,6,4,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step442641 : Forces 13 101 16 [1,7,13,9,0,6,4,0,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step442642 : Forces 13 101 16 [1,7,13,9,15,6,4,0,12,11,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step450396 : Forces 13 101 18 [1,7,13,9,0,6,4,15,12,11,3,2] [17] Required := by
  refine priced 18 [(1,p 0x111ca40a51852882942),(1,p 0x1e3148),(1,p 0x1a2948)] ?_
  decide +kernel

theorem step450397 : Forces 13 101 18 [1,7,13,9,17,6,4,15,12,11,3,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step448740 : Forces 13 101 17 [1,7,13,9,0,6,4,15,12,11,3,2] [] Required := by
  refine splitGap ?_ step450396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442643 : Forces 13 101 16 [1,7,13,9,0,6,4,15,12,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448740
  decide +kernel

theorem step427304 : Forces 13 101 15 [1,7,13,9,0,6,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step442641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442642⟩, True.intro⟩, True.intro⟩, step442643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392513 : Forces 13 101 14 [1,7,13,9,0,6,4,0,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427304
  decide +kernel

theorem step392514 : Forces 13 101 14 [1,7,0,9,13,6,4,0,12,11,3,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step392515 : Forces 13 101 14 [1,7,0,9,0,6,4,13,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step326350 : Forces 13 101 13 [1,7,0,9,0,6,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step392512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392513⟩, True.intro⟩, step392514⟩, True.intro⟩, True.intro⟩, step392515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231812 : Forces 13 101 12 [1,7,0,9,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step326346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326347⟩, True.intro⟩, step326348⟩, True.intro⟩, True.intro⟩, step326349⟩, step326350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151782 : Forces 13 101 11 [1,7,0,9,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231808⟩, True.intro⟩, step231809⟩, True.intro⟩, True.intro⟩, step231810⟩, step231811⟩, step231812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89139 : Forces 13 101 10 [1,7,0,9,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151782
  decide +kernel

theorem step231813 : Forces 13 101 12 [1,7,0,0,9,6,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step231814 : Forces 13 101 12 [1,7,11,0,9,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step326351 : Forces 13 101 13 [1,7,0,11,9,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step326352 : Forces 13 101 13 [1,7,12,11,9,6,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step392516 : Forces 13 101 14 [1,7,0,11,9,6,4,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392517 : Forces 13 101 14 [1,7,13,11,9,6,4,12,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step427305 : Forces 13 101 15 [1,7,0,11,9,6,4,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427306 : Forces 13 101 15 [1,7,14,11,9,6,4,12,13,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step427307 : Forces 13 101 15 [1,7,0,11,9,6,4,12,13,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step392518 : Forces 13 101 14 [1,7,0,11,9,6,4,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step427305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392519 : Forces 13 101 14 [1,7,0,11,9,6,4,12,0,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326353 : Forces 13 101 13 [1,7,0,11,9,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step392516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392518⟩, step392519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392520 : Forces 13 101 14 [1,7,0,11,9,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392521 : Forces 13 101 14 [1,7,13,11,9,6,4,0,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step427308 : Forces 13 101 15 [1,7,0,11,9,6,4,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427309 : Forces 13 101 15 [1,7,14,11,9,6,4,13,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step427310 : Forces 13 101 15 [1,7,0,11,9,6,4,13,12,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step392522 : Forces 13 101 14 [1,7,0,11,9,6,4,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step427308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392523 : Forces 13 101 14 [1,7,0,11,9,6,4,0,12,13,3,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step326354 : Forces 13 101 13 [1,7,0,11,9,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392522⟩, True.intro⟩, step392523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326355 : Forces 13 101 13 [1,7,0,11,9,6,4,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step231815 : Forces 13 101 12 [1,7,0,11,9,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326353⟩, step326354⟩, step326355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231816 : Forces 13 101 12 [1,7,0,0,9,6,4,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step326356 : Forces 13 101 13 [1,7,0,0,9,6,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step326357 : Forces 13 101 13 [1,7,12,0,9,6,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step392524 : Forces 13 101 14 [1,7,0,12,9,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392525 : Forces 13 101 14 [1,7,13,12,9,6,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step427311 : Forces 13 101 15 [1,7,0,12,9,6,4,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427312 : Forces 13 101 15 [1,7,14,12,9,6,4,13,11,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step427313 : Forces 13 101 15 [1,7,0,12,9,6,4,13,11,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step392526 : Forces 13 101 14 [1,7,0,12,9,6,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step427311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392527 : Forces 13 101 14 [1,7,0,12,9,6,4,0,11,13,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step326358 : Forces 13 101 13 [1,7,0,12,9,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392526⟩, True.intro⟩, step392527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392528 : Forces 13 101 14 [1,7,0,0,9,6,4,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step427314 : Forces 13 101 15 [1,7,13,0,9,6,4,12,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427315 : Forces 13 101 15 [1,7,13,14,9,6,4,12,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step427316 : Forces 13 101 15 [1,7,13,0,9,6,4,12,11,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step392529 : Forces 13 101 14 [1,7,13,0,9,6,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step427314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392530 : Forces 13 101 14 [1,7,0,13,9,6,4,12,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step392531 : Forces 13 101 14 [1,7,0,0,9,6,4,12,11,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326359 : Forces 13 101 13 [1,7,0,0,9,6,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step392528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392529⟩, step392530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326360 : Forces 13 101 13 [1,7,0,0,9,6,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step231817 : Forces 13 101 12 [1,7,0,0,9,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326357⟩, step326358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326359⟩, True.intro⟩, step326360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231818 : Forces 13 101 12 [1,7,0,0,9,6,4,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x32890838b1c318818c2),(1,p 0x2a890838b1c318818c2),(2,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step151783 : Forces 13 101 11 [1,7,0,0,9,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231814⟩, step231815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231816⟩, step231817⟩, step231818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89140 : Forces 13 101 10 [1,7,0,0,9,6,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151783
  decide +kernel

theorem step231819 : Forces 13 101 12 [1,7,0,0,0,6,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step231820 : Forces 13 101 12 [1,7,11,0,0,6,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step326361 : Forces 13 101 13 [1,7,0,11,0,6,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step326362 : Forces 13 101 13 [1,7,12,11,0,6,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step427317 : Forces 13 101 15 [1,7,0,11,12,6,4,9,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step427318 : Forces 13 101 15 [1,7,14,11,12,6,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step427319 : Forces 13 101 15 [1,7,0,11,12,6,4,9,14,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step427320 : Forces 13 101 15 [1,7,0,11,12,6,4,9,0,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392532 : Forces 13 101 14 [1,7,0,11,12,6,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step427317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427319⟩, step427320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326363 : Forces 13 101 13 [1,7,0,11,12,6,4,9,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392532
  decide +kernel

theorem step427321 : Forces 13 101 15 [1,7,0,11,0,6,4,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427322 : Forces 13 101 15 [1,7,14,11,0,6,4,9,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step427323 : Forces 13 101 15 [1,7,0,11,14,6,4,9,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step427324 : Forces 13 101 15 [1,7,0,11,0,6,4,9,12,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392533 : Forces 13 101 14 [1,7,0,11,0,6,4,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step427321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427322⟩, True.intro⟩, step427323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326364 : Forces 13 101 13 [1,7,0,11,0,6,4,9,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392533
  decide +kernel

theorem step326365 : Forces 13 101 13 [1,7,0,11,0,6,4,9,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step231821 : Forces 13 101 12 [1,7,0,11,0,6,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step326361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326362⟩, True.intro⟩, step326363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326364⟩, step326365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231822 : Forces 13 101 12 [1,7,0,0,11,6,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step326366 : Forces 13 101 13 [1,7,0,0,0,6,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step326367 : Forces 13 101 13 [1,7,12,0,0,6,4,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step427325 : Forces 13 101 15 [1,7,0,12,0,6,4,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step442644 : Forces 13 101 16 [1,7,14,12,0,6,4,9,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442645 : Forces 13 101 16 [1,7,14,12,15,6,4,9,11,0,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step442646 : Forces 13 101 16 [1,7,14,12,0,6,4,9,11,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step427326 : Forces 13 101 15 [1,7,14,12,0,6,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step442644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427327 : Forces 13 101 15 [1,7,0,12,14,6,4,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step427328 : Forces 13 101 15 [1,7,0,12,0,6,4,9,11,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392534 : Forces 13 101 14 [1,7,0,12,0,6,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step427325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427326⟩, True.intro⟩, step427327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326368 : Forces 13 101 13 [1,7,0,12,0,6,4,9,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step392534
  decide +kernel

theorem step326369 : Forces 13 101 13 [1,7,0,0,12,6,4,9,11,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x18a50b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step326370 : Forces 13 101 13 [1,7,0,0,0,6,4,9,11,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step231823 : Forces 13 101 12 [1,7,0,0,0,6,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step326366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326367⟩, step326368⟩, step326369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231824 : Forces 13 101 12 [1,7,0,0,0,6,4,9,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x94a469218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step151784 : Forces 13 101 11 [1,7,0,0,0,6,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231820⟩, step231821⟩, step231822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231823⟩, step231824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89141 : Forces 13 101 10 [1,7,0,0,0,6,4,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151784
  decide +kernel

theorem step231825 : Forces 13 101 12 [1,7,0,0,0,6,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step326371 : Forces 13 101 13 [1,7,11,0,0,6,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step392535 : Forces 13 101 14 [1,7,11,12,0,6,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392536 : Forces 13 101 14 [1,7,11,12,13,6,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step392537 : Forces 13 101 14 [1,7,11,12,0,6,4,13,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step392538 : Forces 13 101 14 [1,7,11,12,0,6,4,0,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326372 : Forces 13 101 13 [1,7,11,12,0,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step392535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392536⟩, True.intro⟩, True.intro⟩, step392537⟩, True.intro⟩, step392538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326373 : Forces 13 101 13 [1,7,11,0,12,6,4,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step392539 : Forces 13 101 14 [1,7,11,0,0,6,4,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step392540 : Forces 13 101 14 [1,7,11,13,0,6,4,12,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step392541 : Forces 13 101 14 [1,7,11,0,13,6,4,12,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step392542 : Forces 13 101 14 [1,7,11,0,0,6,4,12,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326374 : Forces 13 101 13 [1,7,11,0,0,6,4,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step392539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392540⟩, step392541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392543 : Forces 13 101 14 [1,7,11,0,0,6,4,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step392544 : Forces 13 101 14 [1,7,11,13,0,6,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step392545 : Forces 13 101 14 [1,7,11,0,13,6,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step392546 : Forces 13 101 14 [1,7,11,0,0,6,4,13,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step326375 : Forces 13 101 13 [1,7,11,0,0,6,4,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step392543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392544⟩, step392545⟩, True.intro⟩, True.intro⟩, step392546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231826 : Forces 13 101 12 [1,7,11,0,0,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step326371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326372⟩, step326373⟩, True.intro⟩, True.intro⟩, step326374⟩, True.intro⟩, step326375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326376 : Forces 13 101 13 [1,7,0,11,0,6,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392547 : Forces 13 101 14 [1,7,12,11,0,6,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392548 : Forces 13 101 14 [1,7,12,11,13,6,4,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step392549 : Forces 13 101 14 [1,7,12,11,0,6,4,13,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step427329 : Forces 13 101 15 [1,7,12,11,0,6,4,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step427330 : Forces 13 101 15 [1,7,12,11,14,6,4,0,9,13,3,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step427331 : Forces 13 101 15 [1,7,12,11,0,6,4,14,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step392550 : Forces 13 101 14 [1,7,12,11,0,6,4,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step427329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427330⟩, True.intro⟩, True.intro⟩, step427331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326377 : Forces 13 101 13 [1,7,12,11,0,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step392547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392548⟩, True.intro⟩, True.intro⟩, step392549⟩, True.intro⟩, step392550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392551 : Forces 13 101 14 [1,7,0,11,12,6,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step427332 : Forces 13 101 15 [1,7,13,11,12,6,4,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427333 : Forces 13 101 15 [1,7,13,11,12,6,4,14,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step427334 : Forces 13 101 15 [1,7,13,11,12,6,4,0,9,14,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step392552 : Forces 13 101 14 [1,7,13,11,12,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step427332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427333⟩, True.intro⟩, step427334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392553 : Forces 13 101 14 [1,7,0,11,12,6,4,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step392554 : Forces 13 101 14 [1,7,0,11,12,6,4,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326378 : Forces 13 101 13 [1,7,0,11,12,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step392551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392553⟩, True.intro⟩, step392554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392555 : Forces 13 101 14 [1,7,0,11,0,6,4,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392556 : Forces 13 101 14 [1,7,13,11,0,6,4,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step427335 : Forces 13 101 15 [1,7,0,11,13,6,4,12,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427336 : Forces 13 101 15 [1,7,14,11,13,6,4,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step427337 : Forces 13 101 15 [1,7,0,11,13,6,4,12,9,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392557 : Forces 13 101 14 [1,7,0,11,13,6,4,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step427335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392558 : Forces 13 101 14 [1,7,0,11,0,6,4,12,9,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326379 : Forces 13 101 13 [1,7,0,11,0,6,4,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step392555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392556⟩, True.intro⟩, step392557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392559 : Forces 13 101 14 [1,7,0,11,0,6,4,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392560 : Forces 13 101 14 [1,7,13,11,0,6,4,0,9,12,3,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step392561 : Forces 13 101 14 [1,7,0,11,13,6,4,0,9,12,3,2] [] Required := by
  refine collision 3 5 8 11 24 ?_
  decide +kernel

theorem step392562 : Forces 13 101 14 [1,7,0,11,0,6,4,13,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step326380 : Forces 13 101 13 [1,7,0,11,0,6,4,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step392559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392560⟩, True.intro⟩, step392561⟩, True.intro⟩, True.intro⟩, step392562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231827 : Forces 13 101 12 [1,7,0,11,0,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step326376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326377⟩, True.intro⟩, step326378⟩, True.intro⟩, True.intro⟩, step326379⟩, True.intro⟩, step326380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326381 : Forces 13 101 13 [1,7,0,0,11,6,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step392563 : Forces 13 101 14 [1,7,12,0,11,6,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427338 : Forces 13 101 15 [1,7,12,13,11,6,4,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427339 : Forces 13 101 15 [1,7,12,13,11,6,4,14,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step427340 : Forces 13 101 15 [1,7,12,13,11,6,4,0,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392564 : Forces 13 101 14 [1,7,12,13,11,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step427338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427339⟩, True.intro⟩, step427340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392565 : Forces 13 101 14 [1,7,12,0,11,6,4,13,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step427341 : Forces 13 101 15 [1,7,12,0,11,6,4,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step427342 : Forces 13 101 15 [1,7,12,14,11,6,4,0,9,13,3,2] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step427343 : Forces 13 101 15 [1,7,12,0,11,6,4,14,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step392566 : Forces 13 101 14 [1,7,12,0,11,6,4,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step427341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326382 : Forces 13 101 13 [1,7,12,0,11,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step392563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392565⟩, True.intro⟩, step392566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392567 : Forces 13 101 14 [1,7,0,12,11,6,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392568 : Forces 13 101 14 [1,7,13,12,11,6,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step392569 : Forces 13 101 14 [1,7,0,12,11,6,4,13,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step427344 : Forces 13 101 15 [1,7,0,12,11,6,4,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step427345 : Forces 13 101 15 [1,7,14,12,11,6,4,0,9,13,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step427346 : Forces 13 101 15 [1,7,0,12,11,6,4,14,9,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step392570 : Forces 13 101 14 [1,7,0,12,11,6,4,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step427344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326383 : Forces 13 101 13 [1,7,0,12,11,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step392567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392569⟩, True.intro⟩, step392570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326384 : Forces 13 101 13 [1,7,0,0,11,6,4,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step326385 : Forces 13 101 13 [1,7,0,0,11,6,4,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231828 : Forces 13 101 12 [1,7,0,0,11,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step326381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326382⟩, step326383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326384⟩, True.intro⟩, step326385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326386 : Forces 13 101 13 [1,7,0,0,0,6,4,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step326387 : Forces 13 101 13 [1,7,12,0,0,6,4,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step392571 : Forces 13 101 14 [1,7,0,12,0,6,4,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392572 : Forces 13 101 14 [1,7,13,12,0,6,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step427347 : Forces 13 101 15 [1,7,0,12,13,6,4,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427348 : Forces 13 101 15 [1,7,14,12,13,6,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step427349 : Forces 13 101 15 [1,7,0,12,13,6,4,11,9,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step392573 : Forces 13 101 14 [1,7,0,12,13,6,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step427347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392574 : Forces 13 101 14 [1,7,0,12,0,6,4,11,9,13,3,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step326388 : Forces 13 101 13 [1,7,0,12,0,6,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step392571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392572⟩, True.intro⟩, step392573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392575 : Forces 13 101 14 [1,7,0,0,12,6,4,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step392576 : Forces 13 101 14 [1,7,13,0,12,6,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step427350 : Forces 13 101 15 [1,7,0,13,12,6,4,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427351 : Forces 13 101 15 [1,7,14,13,12,6,4,11,9,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step427352 : Forces 13 101 15 [1,7,0,13,12,6,4,11,9,14,3,2] [] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step392577 : Forces 13 101 14 [1,7,0,13,12,6,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step427350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392578 : Forces 13 101 14 [1,7,0,0,12,6,4,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326389 : Forces 13 101 13 [1,7,0,0,12,6,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step392575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392576⟩, step392577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326390 : Forces 13 101 13 [1,7,0,0,0,6,4,11,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231829 : Forces 13 101 12 [1,7,0,0,0,6,4,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step326386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326387⟩, step326388⟩, step326389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231830 : Forces 13 101 12 [1,7,0,0,0,6,4,0,9,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step151785 : Forces 13 101 11 [1,7,0,0,0,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231826⟩, step231827⟩, step231828⟩, True.intro⟩, True.intro⟩, step231829⟩, True.intro⟩, step231830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89142 : Forces 13 101 10 [1,7,0,0,0,6,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151785
  decide +kernel

theorem step89143 : Forces 13 101 10 [1,7,0,0,0,6,4,0,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x1344841c69218c6),(1,p 0x4c842069218c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step42922 : Forces 13 101 9 [1,7,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89138⟩, step89139⟩, step89140⟩, True.intro⟩, True.intro⟩, step89141⟩, step89142⟩, step89143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19270 : Forces 13 101 8 [1,7,0,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42922
  decide +kernel

end Pure13L101
