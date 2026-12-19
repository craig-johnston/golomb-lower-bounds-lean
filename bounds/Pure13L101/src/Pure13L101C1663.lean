import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42930 : Forces 13 101 9 [1,0,0,7,0,6,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step231863 : Forces 13 101 12 [1,8,0,7,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step326415 : Forces 13 101 13 [1,8,11,7,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step326416 : Forces 13 101 13 [1,8,11,7,12,6,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step392595 : Forces 13 101 14 [1,8,11,7,0,6,4,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step392596 : Forces 13 101 14 [1,8,11,7,13,6,4,12,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427368 : Forces 13 101 15 [1,8,11,7,0,6,4,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427369 : Forces 13 101 15 [1,8,11,7,14,6,4,12,13,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427370 : Forces 13 101 15 [1,8,11,7,0,6,4,12,13,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392597 : Forces 13 101 14 [1,8,11,7,0,6,4,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step427368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392598 : Forces 13 101 14 [1,8,11,7,0,6,4,12,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326417 : Forces 13 101 13 [1,8,11,7,0,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step392595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392597⟩, step392598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392599 : Forces 13 101 14 [1,8,11,7,0,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392600 : Forces 13 101 14 [1,8,11,7,13,6,4,0,12,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step427371 : Forces 13 101 15 [1,8,11,7,0,6,4,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step427372 : Forces 13 101 15 [1,8,11,7,14,6,4,13,12,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427373 : Forces 13 101 15 [1,8,11,7,0,6,4,13,12,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392601 : Forces 13 101 14 [1,8,11,7,0,6,4,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step427371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392602 : Forces 13 101 14 [1,8,11,7,0,6,4,0,12,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step326418 : Forces 13 101 13 [1,8,11,7,0,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392600⟩, True.intro⟩, True.intro⟩, step392601⟩, True.intro⟩, step392602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392603 : Forces 13 101 14 [1,8,11,7,0,6,4,0,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step392604 : Forces 13 101 14 [1,8,11,7,13,6,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step392605 : Forces 13 101 14 [1,8,11,7,0,6,4,13,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step427374 : Forces 13 101 15 [1,8,11,7,0,6,4,0,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step427375 : Forces 13 101 15 [1,8,11,7,14,6,4,0,13,12,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step427376 : Forces 13 101 15 [1,8,11,7,0,6,4,14,13,12,3,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step392606 : Forces 13 101 14 [1,8,11,7,0,6,4,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step427374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427375⟩, True.intro⟩, True.intro⟩, step427376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326419 : Forces 13 101 13 [1,8,11,7,0,6,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step392603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392604⟩, True.intro⟩, True.intro⟩, step392605⟩, step392606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231864 : Forces 13 101 12 [1,8,11,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326416⟩, True.intro⟩, True.intro⟩, step326417⟩, step326418⟩, step326419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326420 : Forces 13 101 13 [1,8,0,7,11,6,4,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step326421 : Forces 13 101 13 [1,8,12,7,11,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step392607 : Forces 13 101 14 [1,8,0,7,11,6,4,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392608 : Forces 13 101 14 [1,8,13,7,11,6,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step427377 : Forces 13 101 15 [1,8,0,7,11,6,4,12,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427378 : Forces 13 101 15 [1,8,14,7,11,6,4,12,13,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step427379 : Forces 13 101 15 [1,8,0,7,11,6,4,12,13,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step392609 : Forces 13 101 14 [1,8,0,7,11,6,4,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step427377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392610 : Forces 13 101 14 [1,8,0,7,11,6,4,12,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326422 : Forces 13 101 13 [1,8,0,7,11,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step392607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392609⟩, step392610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392611 : Forces 13 101 14 [1,8,0,7,11,6,4,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392612 : Forces 13 101 14 [1,8,13,7,11,6,4,0,12,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step392613 : Forces 13 101 14 [1,8,0,7,11,6,4,13,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step392614 : Forces 13 101 14 [1,8,0,7,11,6,4,0,12,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326423 : Forces 13 101 13 [1,8,0,7,11,6,4,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step392611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392613⟩, True.intro⟩, step392614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326424 : Forces 13 101 13 [1,8,0,7,11,6,4,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231865 : Forces 13 101 12 [1,8,0,7,11,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step326420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326422⟩, step326423⟩, step326424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326425 : Forces 13 101 13 [1,8,0,7,0,6,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step326426 : Forces 13 101 13 [1,8,12,7,0,6,4,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392615 : Forces 13 101 14 [1,8,0,7,12,6,4,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392616 : Forces 13 101 14 [1,8,13,7,12,6,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step427380 : Forces 13 101 15 [1,8,0,7,12,6,4,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427381 : Forces 13 101 15 [1,8,14,7,12,6,4,11,13,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step427382 : Forces 13 101 15 [1,8,0,7,12,6,4,11,13,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step392617 : Forces 13 101 14 [1,8,0,7,12,6,4,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step427380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392618 : Forces 13 101 14 [1,8,0,7,12,6,4,11,0,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326427 : Forces 13 101 13 [1,8,0,7,12,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step392615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392617⟩, step392618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392619 : Forces 13 101 14 [1,8,0,7,0,6,4,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392620 : Forces 13 101 14 [1,8,13,7,0,6,4,11,12,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step392621 : Forces 13 101 14 [1,8,0,7,13,6,4,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step427383 : Forces 13 101 15 [1,8,0,7,0,6,4,11,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step427384 : Forces 13 101 15 [1,8,14,7,0,6,4,11,12,13,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step427385 : Forces 13 101 15 [1,8,0,7,14,6,4,11,12,13,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step392622 : Forces 13 101 14 [1,8,0,7,0,6,4,11,12,13,3,2] [] Required := by
  refine splitGap ?_ step427383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427384⟩, True.intro⟩, step427385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326428 : Forces 13 101 13 [1,8,0,7,0,6,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step392619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392620⟩, True.intro⟩, step392621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326429 : Forces 13 101 13 [1,8,0,7,0,6,4,11,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231866 : Forces 13 101 12 [1,8,0,7,0,6,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step326425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326426⟩, True.intro⟩, step326427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326428⟩, step326429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326430 : Forces 13 101 13 [1,8,0,7,0,6,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step392623 : Forces 13 101 14 [1,8,12,7,0,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step392624 : Forces 13 101 14 [1,8,12,7,13,6,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step392625 : Forces 13 101 14 [1,8,12,7,0,6,4,13,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step392626 : Forces 13 101 14 [1,8,12,7,0,6,4,0,11,13,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step326431 : Forces 13 101 13 [1,8,12,7,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392624⟩, True.intro⟩, True.intro⟩, step392625⟩, True.intro⟩, step392626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392627 : Forces 13 101 14 [1,8,0,7,12,6,4,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step392628 : Forces 13 101 14 [1,8,13,7,12,6,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step427386 : Forces 13 101 15 [1,8,0,7,12,6,4,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427387 : Forces 13 101 15 [1,8,14,7,12,6,4,13,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step427388 : Forces 13 101 15 [1,8,0,7,12,6,4,13,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step392629 : Forces 13 101 14 [1,8,0,7,12,6,4,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step427386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392630 : Forces 13 101 14 [1,8,0,7,12,6,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step326432 : Forces 13 101 13 [1,8,0,7,12,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step392627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392629⟩, True.intro⟩, step392630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392631 : Forces 13 101 14 [1,8,0,7,0,6,4,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392632 : Forces 13 101 14 [1,8,13,7,0,6,4,12,11,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step392633 : Forces 13 101 14 [1,8,0,7,13,6,4,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step392634 : Forces 13 101 14 [1,8,0,7,0,6,4,12,11,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step326433 : Forces 13 101 13 [1,8,0,7,0,6,4,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step392631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392632⟩, True.intro⟩, step392633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392635 : Forces 13 101 14 [1,8,0,7,0,6,4,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392636 : Forces 13 101 14 [1,8,13,7,0,6,4,0,11,12,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step392637 : Forces 13 101 14 [1,8,0,7,13,6,4,0,11,12,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step392638 : Forces 13 101 14 [1,8,0,7,0,6,4,13,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step326434 : Forces 13 101 13 [1,8,0,7,0,6,4,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step392635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392636⟩, True.intro⟩, step392637⟩, True.intro⟩, True.intro⟩, step392638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231867 : Forces 13 101 12 [1,8,0,7,0,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326431⟩, True.intro⟩, step326432⟩, True.intro⟩, True.intro⟩, step326433⟩, True.intro⟩, step326434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326435 : Forces 13 101 13 [1,8,0,7,0,6,4,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step392639 : Forces 13 101 14 [1,8,12,7,0,6,4,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x65925071283111ca40a51852882942),(1,p 0xca64a0e21061e3148),(1,p 0x4d321071a2948)] ?_
  decide +kernel

theorem step392640 : Forces 13 101 14 [1,8,12,7,13,6,4,0,0,11,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step442648 : Forces 13 101 16 [1,8,12,7,0,6,4,13,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442649 : Forces 13 101 16 [1,8,12,7,15,6,4,13,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step442650 : Forces 13 101 16 [1,8,12,7,0,6,4,13,15,11,3,2] [] Required := by
  refine collision 0 4 7 9 28 ?_
  decide +kernel

theorem step427389 : Forces 13 101 15 [1,8,12,7,0,6,4,13,0,11,3,2] [] Required := by
  refine splitGap ?_ step442648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392641 : Forces 13 101 14 [1,8,12,7,0,6,4,13,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427389
  decide +kernel

theorem step392642 : Forces 13 101 14 [1,8,12,7,0,6,4,0,13,11,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step326436 : Forces 13 101 13 [1,8,12,7,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step392639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392640⟩, True.intro⟩, True.intro⟩, step392641⟩, step392642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392643 : Forces 13 101 14 [1,8,0,7,12,6,4,0,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step392644 : Forces 13 101 14 [1,8,13,7,12,6,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step392645 : Forces 13 101 14 [1,8,0,7,12,6,4,13,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step392646 : Forces 13 101 14 [1,8,0,7,12,6,4,0,13,11,3,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step326437 : Forces 13 101 13 [1,8,0,7,12,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step392643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392645⟩, step392646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326438 : Forces 13 101 13 [1,8,0,7,0,6,4,12,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step392647 : Forces 13 101 14 [1,8,0,7,0,6,4,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step392648 : Forces 13 101 14 [1,8,13,7,0,6,4,0,12,11,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step392649 : Forces 13 101 14 [1,8,0,7,13,6,4,0,12,11,3,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step392650 : Forces 13 101 14 [1,8,0,7,0,6,4,13,12,11,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step326439 : Forces 13 101 13 [1,8,0,7,0,6,4,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step392647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392648⟩, True.intro⟩, step392649⟩, True.intro⟩, True.intro⟩, step392650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231868 : Forces 13 101 12 [1,8,0,7,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step326435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326436⟩, True.intro⟩, step326437⟩, True.intro⟩, True.intro⟩, step326438⟩, step326439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151793 : Forces 13 101 11 [1,8,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231864⟩, True.intro⟩, step231865⟩, True.intro⟩, True.intro⟩, step231866⟩, step231867⟩, step231868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89175 : Forces 13 101 10 [1,8,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151793
  decide +kernel

theorem step42931 : Forces 13 101 9 [1,8,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89175
  decide +kernel

theorem step89176 : Forces 13 101 10 [1,0,8,7,0,6,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step89177 : Forces 13 101 10 [1,9,8,7,0,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89178 : Forces 13 101 10 [1,0,8,7,9,6,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step231869 : Forces 13 101 12 [1,0,8,7,0,6,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step231870 : Forces 13 101 12 [1,11,8,7,0,6,4,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step231871 : Forces 13 101 12 [1,0,8,7,11,6,4,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step326440 : Forces 13 101 13 [1,0,8,7,0,6,4,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step326441 : Forces 13 101 13 [1,12,8,7,0,6,4,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step326442 : Forces 13 101 13 [1,0,8,7,12,6,4,9,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step326443 : Forces 13 101 13 [1,0,8,7,0,6,4,9,11,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step231872 : Forces 13 101 12 [1,0,8,7,0,6,4,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step326440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step326441⟩, True.intro⟩, True.intro⟩, step326442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231873 : Forces 13 101 12 [1,0,8,7,0,6,4,9,0,11,3,2] [] Required := by
  refine priced 40 [(2,p 0x64c4a0624e29262241481ca3162882),(1,p 0x12948d14a40a1082),(11,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step151794 : Forces 13 101 11 [1,0,8,7,0,6,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step231869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231870⟩, True.intro⟩, True.intro⟩, step231871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231872⟩, step231873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89179 : Forces 13 101 10 [1,0,8,7,0,6,4,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151794
  decide +kernel

theorem step89180 : Forces 13 101 10 [1,0,8,7,0,6,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step231874 : Forces 13 101 12 [1,0,8,7,0,6,4,0,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step231875 : Forces 13 101 12 [1,11,8,7,0,6,4,0,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step231876 : Forces 13 101 12 [1,0,8,7,11,6,4,0,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step231877 : Forces 13 101 12 [1,0,8,7,0,6,4,11,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step231878 : Forces 13 101 12 [1,0,8,7,0,6,4,0,11,9,3,2] [] Required := by
  refine priced 10003 [(278,p 0x32520e25062239481ca3122082),(92,p 0x264a0e21061e394818a3122082),(1297,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step151795 : Forces 13 101 11 [1,0,8,7,0,6,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step231874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231875⟩, True.intro⟩, True.intro⟩, step231876⟩, True.intro⟩, True.intro⟩, step231877⟩, step231878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89181 : Forces 13 101 10 [1,0,8,7,0,6,4,0,0,9,3,2] [] Required := by
  refine advance 5 7 ?_ step151795
  decide +kernel

theorem step42932 : Forces 13 101 9 [1,0,8,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89177⟩, True.intro⟩, True.intro⟩, step89178⟩, True.intro⟩, True.intro⟩, step89179⟩, step89180⟩, step89181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42933 : Forces 13 101 9 [1,0,0,7,8,6,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step89182 : Forces 13 101 10 [1,0,0,7,0,6,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step89183 : Forces 13 101 10 [1,9,0,7,0,6,4,8,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step231879 : Forces 13 101 12 [1,0,9,7,0,6,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step231880 : Forces 13 101 12 [1,11,9,7,0,6,4,8,0,0,3,2] [] Required := by
  refine collision 0 2 6 8 12 ?_
  decide +kernel

theorem step231881 : Forces 13 101 12 [1,0,9,7,11,6,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step231882 : Forces 13 101 12 [1,0,9,7,0,6,4,8,11,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520628e2d462641481ca3162882),(2143,p 0xa1082)] ?_
  decide +kernel

theorem step231883 : Forces 13 101 12 [1,0,9,7,0,6,4,8,0,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step151796 : Forces 13 101 11 [1,0,9,7,0,6,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231880⟩, True.intro⟩, True.intro⟩, step231881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231882⟩, step231883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89184 : Forces 13 101 10 [1,0,9,7,0,6,4,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151796
  decide +kernel

theorem step89185 : Forces 13 101 10 [1,0,0,7,9,6,4,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step89186 : Forces 13 101 10 [1,0,0,7,0,6,4,8,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89187 : Forces 13 101 10 [1,0,0,7,0,6,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42934 : Forces 13 101 9 [1,0,0,7,0,6,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step89182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89183⟩, step89184⟩, True.intro⟩, step89185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89186⟩, step89187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42935 : Forces 13 101 9 [1,0,0,7,0,6,4,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step89188 : Forces 13 101 10 [1,0,0,7,0,6,4,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step89189 : Forces 13 101 10 [1,9,0,7,0,6,4,0,0,8,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89190 : Forces 13 101 10 [1,0,9,7,0,6,4,0,0,8,3,2] [] Required := by
  refine priced 9998 [(185,p 0xcb25a0e25062239481ca3122082),(741,p 0xca64a0e21061e394814a3122082),(370,p 0x653250710830f18a4122082),(1111,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step89191 : Forces 13 101 10 [1,0,0,7,9,6,4,0,0,8,3,2] [] Required := by
  refine priced 9998 [(517,p 0x65931071083084146962882),(345,p 0x1944841c58e1882),(862,p 0x1544841c48a1082),(690,p 0x4c842038a1082),(689,p 0x842038a1082)] ?_
  decide +kernel

theorem step89192 : Forces 13 101 10 [1,0,0,7,0,6,4,9,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step89193 : Forces 13 101 10 [1,0,0,7,0,6,4,0,9,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3c62904922082),(1,p 0x4c941c420c3c629048e1882)] ?_
  decide +kernel

theorem step42936 : Forces 13 101 9 [1,0,0,7,0,6,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step89188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89189⟩, step89190⟩, True.intro⟩, step89191⟩, True.intro⟩, True.intro⟩, step89192⟩, step89193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19272 : Forces 13 101 8 [1,0,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42931⟩, step42932⟩, True.intro⟩, step42933⟩, True.intro⟩, True.intro⟩, step42934⟩, step42935⟩, step42936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42937 : Forces 13 101 9 [1,0,0,0,7,6,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step231884 : Forces 13 101 12 [1,8,0,0,7,6,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step231885 : Forces 13 101 12 [1,8,11,0,7,6,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x65344841c2908),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step231886 : Forces 13 101 12 [1,8,0,11,7,6,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0xcb29928389418420a34418820c2),(416,p 0xcb29928389418420a2c418820c2),(417,p 0xcb29928388418420a2c418820c2),(833,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step231887 : Forces 13 101 12 [1,8,0,0,7,6,4,11,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step326444 : Forces 13 101 13 [1,8,0,0,7,6,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step427390 : Forces 13 101 15 [1,8,12,0,7,6,4,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427391 : Forces 13 101 15 [1,8,12,14,7,6,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step442651 : Forces 13 101 16 [1,8,12,0,7,6,4,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442652 : Forces 13 101 16 [1,8,12,15,7,6,4,14,11,0,3,2] [] Required := by
  refine collision 1 4 5 9 35 ?_
  decide +kernel

theorem step442653 : Forces 13 101 16 [1,8,12,0,7,6,4,14,11,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step427392 : Forces 13 101 15 [1,8,12,0,7,6,4,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step442651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427393 : Forces 13 101 15 [1,8,12,0,7,6,4,0,11,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step392651 : Forces 13 101 14 [1,8,12,0,7,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step427390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427392⟩, True.intro⟩, step427393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326445 : Forces 13 101 13 [1,8,12,0,7,6,4,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392651
  decide +kernel

theorem step427394 : Forces 13 101 15 [1,8,0,12,7,6,4,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step442654 : Forces 13 101 16 [1,8,14,12,7,6,4,0,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442655 : Forces 13 101 16 [1,8,14,12,7,6,4,15,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step442656 : Forces 13 101 16 [1,8,14,12,7,6,4,0,11,15,3,2] [] Required := by
  refine collision 3 7 8 11 29 ?_
  decide +kernel

theorem step427395 : Forces 13 101 15 [1,8,14,12,7,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step442654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442655⟩, True.intro⟩, step442656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427396 : Forces 13 101 15 [1,8,0,12,7,6,4,14,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step427397 : Forces 13 101 15 [1,8,0,12,7,6,4,0,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step392652 : Forces 13 101 14 [1,8,0,12,7,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step427394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427396⟩, True.intro⟩, step427397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326446 : Forces 13 101 13 [1,8,0,12,7,6,4,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392652
  decide +kernel

theorem step326447 : Forces 13 101 13 [1,8,0,0,7,6,4,12,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48f24318818c2),(1,p 0x18a50b1c318818c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step326448 : Forces 13 101 13 [1,8,0,0,7,6,4,0,11,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step231888 : Forces 13 101 12 [1,8,0,0,7,6,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step326444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326445⟩, step326446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326447⟩, True.intro⟩, step326448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231889 : Forces 13 101 12 [1,8,0,0,7,6,4,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x32890838b1c318818c2),(1,p 0x2a890838b1c318818c2),(2,p 0x4d121071618c6)] ?_
  decide +kernel

theorem step151797 : Forces 13 101 11 [1,8,0,0,7,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231885⟩, step231886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231887⟩, step231888⟩, step231889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89194 : Forces 13 101 10 [1,8,0,0,7,6,4,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151797
  decide +kernel

theorem step42938 : Forces 13 101 9 [1,8,0,0,7,6,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89194
  decide +kernel

theorem step89195 : Forces 13 101 10 [1,0,8,0,7,6,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step89196 : Forces 13 101 10 [1,9,8,0,7,6,4,0,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89197 : Forces 13 101 10 [1,0,8,9,7,6,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step89198 : Forces 13 101 10 [1,0,8,0,7,6,4,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step231890 : Forces 13 101 12 [1,0,8,0,7,6,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step427398 : Forces 13 101 15 [1,11,8,0,7,6,4,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427399 : Forces 13 101 15 [1,11,8,14,7,6,4,0,9,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step442657 : Forces 13 101 16 [1,11,8,0,7,6,4,14,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442658 : Forces 13 101 16 [1,11,8,15,7,6,4,14,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step442659 : Forces 13 101 16 [1,11,8,0,7,6,4,14,9,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step427400 : Forces 13 101 15 [1,11,8,0,7,6,4,14,9,0,3,2] [] Required := by
  refine splitGap ?_ step442657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427401 : Forces 13 101 15 [1,11,8,0,7,6,4,0,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392653 : Forces 13 101 14 [1,11,8,0,7,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step427398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427400⟩, True.intro⟩, step427401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326449 : Forces 13 101 13 [1,11,8,0,7,6,4,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392653
  decide +kernel

theorem step231891 : Forces 13 101 12 [1,11,8,0,7,6,4,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326449
  decide +kernel

theorem step231892 : Forces 13 101 12 [1,0,8,11,7,6,4,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step231893 : Forces 13 101 12 [1,0,8,0,7,6,4,11,9,0,3,2] [] Required := by
  refine priced 10000 [(156,p 0xc98a48c520628e314614a29320831e3882),(469,p 0xc98a48d14830e1882),(1563,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step231894 : Forces 13 101 12 [1,0,8,0,7,6,4,0,9,11,3,2] [] Required := by
  refine priced 80 [(3,p 0x2a4a0e250610828f18830e1882),(5,p 0x13210710830f18830e1882),(12,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step151798 : Forces 13 101 11 [1,0,8,0,7,6,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step231890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231891⟩, True.intro⟩, step231892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231893⟩, True.intro⟩, step231894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89199 : Forces 13 101 10 [1,0,8,0,7,6,4,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151798
  decide +kernel

theorem step89200 : Forces 13 101 10 [1,0,8,0,7,6,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42939 : Forces 13 101 9 [1,0,8,0,7,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step89195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89196⟩, True.intro⟩, step89197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89198⟩, step89199⟩, step89200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42940 : Forces 13 101 9 [1,0,0,8,7,6,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step42941 : Forces 13 101 9 [1,0,0,0,7,6,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step89201 : Forces 13 101 10 [1,0,0,0,7,6,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step89202 : Forces 13 101 10 [1,9,0,0,7,6,4,0,8,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step231895 : Forces 13 101 12 [1,0,9,0,7,6,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step427402 : Forces 13 101 15 [1,11,9,0,7,6,4,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427403 : Forces 13 101 15 [1,11,9,14,7,6,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step427404 : Forces 13 101 15 [1,11,9,0,7,6,4,14,8,0,3,2] [] Required := by
  refine priced 42 [(2,p 0x64c5246290314718a30c51499041872083902),(1,p 0x1931491a2106)] ?_
  decide +kernel

theorem step427405 : Forces 13 101 15 [1,11,9,0,7,6,4,0,8,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step392654 : Forces 13 101 14 [1,11,9,0,7,6,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step427402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427404⟩, True.intro⟩, step427405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326450 : Forces 13 101 13 [1,11,9,0,7,6,4,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step392654
  decide +kernel

theorem step231896 : Forces 13 101 12 [1,11,9,0,7,6,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step326450
  decide +kernel

theorem step231897 : Forces 13 101 12 [1,0,9,11,7,6,4,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step231898 : Forces 13 101 12 [1,0,9,0,7,6,4,11,8,0,3,2] [] Required := by
  refine priced 10000 [(156,p 0xc98a48c520628e314614a29320831e3882),(469,p 0xc98a48d14830e1882),(1563,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step231899 : Forces 13 101 12 [1,0,9,0,7,6,4,0,8,11,3,2] [] Required := by
  refine priced 80 [(3,p 0x2a4a0e250610828f18830e1882),(5,p 0x13210710830f18830e1882),(12,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step151799 : Forces 13 101 11 [1,0,9,0,7,6,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step231896⟩, True.intro⟩, step231897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231898⟩, True.intro⟩, step231899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89203 : Forces 13 101 10 [1,0,9,0,7,6,4,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step151799
  decide +kernel

theorem step89204 : Forces 13 101 10 [1,0,0,9,7,6,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89205 : Forces 13 101 10 [1,0,0,0,7,6,4,9,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step89206 : Forces 13 101 10 [1,0,0,0,7,6,4,0,8,9,3,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step42942 : Forces 13 101 9 [1,0,0,0,7,6,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step89201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89202⟩, step89203⟩, step89204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89205⟩, True.intro⟩, step89206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42943 : Forces 13 101 9 [1,0,0,0,7,6,4,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19273 : Forces 13 101 8 [1,0,0,0,7,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42938⟩, step42939⟩, step42940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42941⟩, step42942⟩, step42943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42944 : Forces 13 101 9 [1,0,0,0,0,6,4,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step42945 : Forces 13 101 9 [1,8,0,0,0,6,4,7,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x5c94a459218c6),(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step42946 : Forces 13 101 9 [1,0,8,0,0,6,4,7,0,0,3,2] [] Required := by
  refine priced 10006 [(139,p 0x32c98940c49c624c4d320831e3882),(278,p 0x32c98940c49c624c4d120831a3082),(1250,p 0xca64a5034910830e1882),(277,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step89207 : Forces 13 101 10 [1,0,0,8,0,6,4,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step89208 : Forces 13 101 10 [1,9,0,8,0,6,4,7,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step89209 : Forces 13 101 10 [1,0,9,8,0,6,4,7,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step89210 : Forces 13 101 10 [1,0,0,8,9,6,4,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step89211 : Forces 13 101 10 [1,0,0,8,0,6,4,7,9,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89212 : Forces 13 101 10 [1,0,0,8,0,6,4,7,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step42947 : Forces 13 101 9 [1,0,0,8,0,6,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step89207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89208⟩, step89209⟩, True.intro⟩, step89210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89211⟩, step89212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42948 : Forces 13 101 9 [1,0,0,0,8,6,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42949 : Forces 13 101 9 [1,0,0,0,0,6,4,7,8,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step42950 : Forces 13 101 9 [1,0,0,0,0,6,4,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step19274 : Forces 13 101 8 [1,0,0,0,0,6,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42945⟩, step42946⟩, step42947⟩, step42948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42949⟩, step42950⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
