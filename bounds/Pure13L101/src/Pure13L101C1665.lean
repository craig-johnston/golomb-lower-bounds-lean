import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89226 : Forces 13 101 10 [1,7,0,0,0,0,4,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step231916 : Forces 13 101 12 [1,7,9,0,0,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step326472 : Forces 13 101 13 [1,7,9,11,0,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step392695 : Forces 13 101 14 [1,7,9,11,12,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392696 : Forces 13 101 14 [1,7,9,11,12,13,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step392697 : Forces 13 101 14 [1,7,9,11,12,0,4,6,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step392698 : Forces 13 101 14 [1,7,9,11,12,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326473 : Forces 13 101 13 [1,7,9,11,12,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392696⟩, True.intro⟩, True.intro⟩, step392697⟩, step392698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326474 : Forces 13 101 13 [1,7,9,11,0,12,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step392699 : Forces 13 101 14 [1,7,9,11,0,0,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step427415 : Forces 13 101 15 [1,7,9,11,13,0,4,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427416 : Forces 13 101 15 [1,7,9,11,13,14,4,6,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step427417 : Forces 13 101 15 [1,7,9,11,13,0,4,6,12,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step392700 : Forces 13 101 14 [1,7,9,11,13,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step427415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392701 : Forces 13 101 14 [1,7,9,11,0,13,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step392702 : Forces 13 101 14 [1,7,9,11,0,0,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326475 : Forces 13 101 13 [1,7,9,11,0,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392700⟩, step392701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326476 : Forces 13 101 13 [1,7,9,11,0,0,4,6,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231917 : Forces 13 101 12 [1,7,9,11,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326473⟩, step326474⟩, True.intro⟩, True.intro⟩, step326475⟩, step326476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326477 : Forces 13 101 13 [1,7,9,0,11,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step392703 : Forces 13 101 14 [1,7,9,12,11,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392704 : Forces 13 101 14 [1,7,9,12,11,13,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step392705 : Forces 13 101 14 [1,7,9,12,11,0,4,6,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step392706 : Forces 13 101 14 [1,7,9,12,11,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step326478 : Forces 13 101 13 [1,7,9,12,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392704⟩, True.intro⟩, True.intro⟩, step392705⟩, step392706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326479 : Forces 13 101 13 [1,7,9,0,11,12,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step392707 : Forces 13 101 14 [1,7,9,0,11,0,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step392708 : Forces 13 101 14 [1,7,9,13,11,0,4,6,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step392709 : Forces 13 101 14 [1,7,9,0,11,13,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step392710 : Forces 13 101 14 [1,7,9,0,11,0,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326480 : Forces 13 101 13 [1,7,9,0,11,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392708⟩, True.intro⟩, step392709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326481 : Forces 13 101 13 [1,7,9,0,11,0,4,6,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231918 : Forces 13 101 12 [1,7,9,0,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326478⟩, True.intro⟩, step326479⟩, True.intro⟩, True.intro⟩, step326480⟩, step326481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231919 : Forces 13 101 12 [1,7,9,0,0,11,4,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x32992940949c6962106)] ?_
  decide +kernel

theorem step231920 : Forces 13 101 12 [1,7,9,0,0,0,4,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step231921 : Forces 13 101 12 [1,7,9,0,0,0,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151803 : Forces 13 101 11 [1,7,9,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step231917⟩, step231918⟩, step231919⟩, True.intro⟩, True.intro⟩, step231920⟩, step231921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89227 : Forces 13 101 10 [1,7,9,0,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151803
  decide +kernel

theorem step231922 : Forces 13 101 12 [1,7,0,9,0,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step326482 : Forces 13 101 13 [1,7,11,9,0,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step392711 : Forces 13 101 14 [1,7,11,9,12,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step427418 : Forces 13 101 15 [1,7,11,9,12,13,4,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step427419 : Forces 13 101 15 [1,7,11,9,12,13,4,6,14,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step427420 : Forces 13 101 15 [1,7,11,9,12,13,4,6,0,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step392712 : Forces 13 101 14 [1,7,11,9,12,13,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step427418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427419⟩, step427420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392713 : Forces 13 101 14 [1,7,11,9,12,0,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392714 : Forces 13 101 14 [1,7,11,9,12,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326483 : Forces 13 101 13 [1,7,11,9,12,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392712⟩, True.intro⟩, True.intro⟩, step392713⟩, step392714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392715 : Forces 13 101 14 [1,7,11,9,0,12,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step392716 : Forces 13 101 14 [1,7,11,9,13,12,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step392717 : Forces 13 101 14 [1,7,11,9,0,12,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392718 : Forces 13 101 14 [1,7,11,9,0,12,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326484 : Forces 13 101 13 [1,7,11,9,0,12,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392717⟩, step392718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326485 : Forces 13 101 13 [1,7,11,9,0,0,4,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step392719 : Forces 13 101 14 [1,7,11,9,0,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step427421 : Forces 13 101 15 [1,7,11,9,13,0,4,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427422 : Forces 13 101 15 [1,7,11,9,13,14,4,6,0,12,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step427423 : Forces 13 101 15 [1,7,11,9,13,0,4,6,14,12,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step392720 : Forces 13 101 14 [1,7,11,9,13,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step427421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427422⟩, True.intro⟩, True.intro⟩, step427423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392721 : Forces 13 101 14 [1,7,11,9,0,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392722 : Forces 13 101 14 [1,7,11,9,0,0,4,6,13,12,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step326486 : Forces 13 101 13 [1,7,11,9,0,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392720⟩, step392721⟩, True.intro⟩, True.intro⟩, step392722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231923 : Forces 13 101 12 [1,7,11,9,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326483⟩, step326484⟩, True.intro⟩, True.intro⟩, step326485⟩, step326486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326487 : Forces 13 101 13 [1,7,0,9,11,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step326488 : Forces 13 101 13 [1,7,12,9,11,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392723 : Forces 13 101 14 [1,7,0,9,11,12,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392724 : Forces 13 101 14 [1,7,13,9,11,12,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step392725 : Forces 13 101 14 [1,7,0,9,11,12,4,6,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step392726 : Forces 13 101 14 [1,7,0,9,11,12,4,6,0,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step326489 : Forces 13 101 13 [1,7,0,9,11,12,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392725⟩, step392726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392727 : Forces 13 101 14 [1,7,0,9,11,0,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step392728 : Forces 13 101 14 [1,7,13,9,11,0,4,6,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step427424 : Forces 13 101 15 [1,7,0,9,11,13,4,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427425 : Forces 13 101 15 [1,7,14,9,11,13,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step427426 : Forces 13 101 15 [1,7,0,9,11,13,4,6,12,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step392729 : Forces 13 101 14 [1,7,0,9,11,13,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step427424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392730 : Forces 13 101 14 [1,7,0,9,11,0,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326490 : Forces 13 101 13 [1,7,0,9,11,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392728⟩, True.intro⟩, True.intro⟩, step392729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392731 : Forces 13 101 14 [1,7,0,9,11,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392732 : Forces 13 101 14 [1,7,13,9,11,0,4,6,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step392733 : Forces 13 101 14 [1,7,0,9,11,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392734 : Forces 13 101 14 [1,7,0,9,11,0,4,6,13,12,3,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step326491 : Forces 13 101 13 [1,7,0,9,11,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392732⟩, True.intro⟩, True.intro⟩, step392733⟩, True.intro⟩, True.intro⟩, step392734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231924 : Forces 13 101 12 [1,7,0,9,11,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326488⟩, True.intro⟩, True.intro⟩, step326489⟩, True.intro⟩, True.intro⟩, step326490⟩, step326491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326492 : Forces 13 101 13 [1,7,0,9,0,11,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step326493 : Forces 13 101 13 [1,7,12,9,0,11,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step326494 : Forces 13 101 13 [1,7,0,9,12,11,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step392735 : Forces 13 101 14 [1,7,0,9,0,11,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392736 : Forces 13 101 14 [1,7,13,9,0,11,4,6,12,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step392737 : Forces 13 101 14 [1,7,0,9,13,11,4,6,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step392738 : Forces 13 101 14 [1,7,0,9,0,11,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326495 : Forces 13 101 13 [1,7,0,9,0,11,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392736⟩, True.intro⟩, step392737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326496 : Forces 13 101 13 [1,7,0,9,0,11,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231925 : Forces 13 101 12 [1,7,0,9,0,11,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326493⟩, True.intro⟩, step326494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326495⟩, step326496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326497 : Forces 13 101 13 [1,7,0,9,0,0,4,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step326498 : Forces 13 101 13 [1,7,12,9,0,0,4,6,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step326499 : Forces 13 101 13 [1,7,0,9,12,0,4,6,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step392739 : Forces 13 101 14 [1,7,0,9,0,12,4,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392740 : Forces 13 101 14 [1,7,13,9,0,12,4,6,11,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step392741 : Forces 13 101 14 [1,7,0,9,13,12,4,6,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step392742 : Forces 13 101 14 [1,7,0,9,0,12,4,6,11,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step326500 : Forces 13 101 13 [1,7,0,9,0,12,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step392739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392740⟩, True.intro⟩, step392741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326501 : Forces 13 101 13 [1,7,0,9,0,0,4,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231926 : Forces 13 101 12 [1,7,0,9,0,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step326497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326498⟩, True.intro⟩, step326499⟩, step326500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326502 : Forces 13 101 13 [1,7,0,9,0,0,4,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step392743 : Forces 13 101 14 [1,7,12,9,0,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step442660 : Forces 13 101 16 [1,7,12,9,13,0,4,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442661 : Forces 13 101 16 [1,7,12,9,13,15,4,6,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step442662 : Forces 13 101 16 [1,7,12,9,13,0,4,6,15,11,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step427427 : Forces 13 101 15 [1,7,12,9,13,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442661⟩, True.intro⟩, True.intro⟩, step442662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392744 : Forces 13 101 14 [1,7,12,9,13,0,4,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427427
  decide +kernel

theorem step392745 : Forces 13 101 14 [1,7,12,9,0,13,4,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step392746 : Forces 13 101 14 [1,7,12,9,0,0,4,6,13,11,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step326503 : Forces 13 101 13 [1,7,12,9,0,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392744⟩, step392745⟩, True.intro⟩, True.intro⟩, step392746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392747 : Forces 13 101 14 [1,7,0,9,12,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392748 : Forces 13 101 14 [1,7,13,9,12,0,4,6,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step392749 : Forces 13 101 14 [1,7,0,9,12,13,4,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step392750 : Forces 13 101 14 [1,7,0,9,12,0,4,6,13,11,3,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step326504 : Forces 13 101 13 [1,7,0,9,12,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392748⟩, True.intro⟩, True.intro⟩, step392749⟩, True.intro⟩, True.intro⟩, step392750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326505 : Forces 13 101 13 [1,7,0,9,0,12,4,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326506 : Forces 13 101 13 [1,7,0,9,0,0,4,6,12,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step231927 : Forces 13 101 12 [1,7,0,9,0,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step326502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326503⟩, True.intro⟩, step326504⟩, step326505⟩, True.intro⟩, True.intro⟩, step326506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151804 : Forces 13 101 11 [1,7,0,9,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231923⟩, True.intro⟩, step231924⟩, step231925⟩, True.intro⟩, True.intro⟩, step231926⟩, step231927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89228 : Forces 13 101 10 [1,7,0,9,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151804
  decide +kernel

theorem step231928 : Forces 13 101 12 [1,7,0,0,9,0,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step326507 : Forces 13 101 13 [1,7,11,0,9,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step392751 : Forces 13 101 14 [1,7,11,12,9,0,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step392752 : Forces 13 101 14 [1,7,11,12,9,13,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step392753 : Forces 13 101 14 [1,7,11,12,9,0,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392754 : Forces 13 101 14 [1,7,11,12,9,0,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326508 : Forces 13 101 13 [1,7,11,12,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392752⟩, True.intro⟩, True.intro⟩, step392753⟩, step392754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392755 : Forces 13 101 14 [1,7,11,0,9,12,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step392756 : Forces 13 101 14 [1,7,11,13,9,12,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step392757 : Forces 13 101 14 [1,7,11,0,9,12,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step392758 : Forces 13 101 14 [1,7,11,0,9,12,4,6,0,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326509 : Forces 13 101 13 [1,7,11,0,9,12,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392757⟩, step392758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326510 : Forces 13 101 13 [1,7,11,0,9,0,4,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step392759 : Forces 13 101 14 [1,7,11,0,9,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step427428 : Forces 13 101 15 [1,7,11,13,9,0,4,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step427429 : Forces 13 101 15 [1,7,11,13,9,14,4,6,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step427430 : Forces 13 101 15 [1,7,11,13,9,0,4,6,14,12,3,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step392760 : Forces 13 101 14 [1,7,11,13,9,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step427428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427429⟩, True.intro⟩, True.intro⟩, step427430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392761 : Forces 13 101 14 [1,7,11,0,9,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392762 : Forces 13 101 14 [1,7,11,0,9,0,4,6,13,12,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step326511 : Forces 13 101 13 [1,7,11,0,9,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392760⟩, True.intro⟩, step392761⟩, True.intro⟩, True.intro⟩, step392762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231929 : Forces 13 101 12 [1,7,11,0,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326508⟩, True.intro⟩, step326509⟩, True.intro⟩, True.intro⟩, step326510⟩, step326511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326512 : Forces 13 101 13 [1,7,0,11,9,0,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step326513 : Forces 13 101 13 [1,7,12,11,9,0,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step392763 : Forces 13 101 14 [1,7,0,11,9,12,4,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step392764 : Forces 13 101 14 [1,7,13,11,9,12,4,6,0,0,3,2] [] Required := by
  refine collision 1 4 4 8 31 ?_
  decide +kernel

theorem step427431 : Forces 13 101 15 [1,7,0,11,9,12,4,6,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427432 : Forces 13 101 15 [1,7,14,11,9,12,4,6,13,0,3,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step427433 : Forces 13 101 15 [1,7,0,11,9,12,4,6,13,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392765 : Forces 13 101 14 [1,7,0,11,9,12,4,6,13,0,3,2] [] Required := by
  refine splitGap ?_ step427431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392766 : Forces 13 101 14 [1,7,0,11,9,12,4,6,0,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step326514 : Forces 13 101 13 [1,7,0,11,9,12,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step392763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392765⟩, step392766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392767 : Forces 13 101 14 [1,7,0,11,9,0,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step392768 : Forces 13 101 14 [1,7,13,11,9,0,4,6,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step392769 : Forces 13 101 14 [1,7,0,11,9,13,4,6,12,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step392770 : Forces 13 101 14 [1,7,0,11,9,0,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326515 : Forces 13 101 13 [1,7,0,11,9,0,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392768⟩, True.intro⟩, True.intro⟩, step392769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392771 : Forces 13 101 14 [1,7,0,11,9,0,4,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392772 : Forces 13 101 14 [1,7,13,11,9,0,4,6,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step392773 : Forces 13 101 14 [1,7,0,11,9,13,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step392774 : Forces 13 101 14 [1,7,0,11,9,0,4,6,13,12,3,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step326516 : Forces 13 101 13 [1,7,0,11,9,0,4,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step392771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392772⟩, True.intro⟩, True.intro⟩, step392773⟩, True.intro⟩, True.intro⟩, step392774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231930 : Forces 13 101 12 [1,7,0,11,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326513⟩, True.intro⟩, True.intro⟩, step326514⟩, True.intro⟩, True.intro⟩, step326515⟩, step326516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326517 : Forces 13 101 13 [1,7,0,0,9,11,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step326518 : Forces 13 101 13 [1,7,12,0,9,11,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step326519 : Forces 13 101 13 [1,7,0,12,9,11,4,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step392775 : Forces 13 101 14 [1,7,0,0,9,11,4,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step392776 : Forces 13 101 14 [1,7,13,0,9,11,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step392777 : Forces 13 101 14 [1,7,0,13,9,11,4,6,12,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step392778 : Forces 13 101 14 [1,7,0,0,9,11,4,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326520 : Forces 13 101 13 [1,7,0,0,9,11,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step392775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392776⟩, step392777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326521 : Forces 13 101 13 [1,7,0,0,9,11,4,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231931 : Forces 13 101 12 [1,7,0,0,9,11,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326518⟩, step326519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326520⟩, step326521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326522 : Forces 13 101 13 [1,7,0,0,9,0,4,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step392779 : Forces 13 101 14 [1,7,12,0,9,0,4,6,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step427434 : Forces 13 101 15 [1,7,12,13,9,0,4,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427435 : Forces 13 101 15 [1,7,12,13,9,14,4,6,11,0,3,2] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step427436 : Forces 13 101 15 [1,7,12,13,9,0,4,6,11,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392780 : Forces 13 101 14 [1,7,12,13,9,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step427434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392781 : Forces 13 101 14 [1,7,12,0,9,13,4,6,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step392782 : Forces 13 101 14 [1,7,12,0,9,0,4,6,11,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step326523 : Forces 13 101 13 [1,7,12,0,9,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step392779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392780⟩, True.intro⟩, step392781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326524 : Forces 13 101 13 [1,7,0,12,9,0,4,6,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step326525 : Forces 13 101 13 [1,7,0,0,9,12,4,6,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step326526 : Forces 13 101 13 [1,7,0,0,9,0,4,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step231932 : Forces 13 101 12 [1,7,0,0,9,0,4,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step326522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326523⟩, step326524⟩, True.intro⟩, step326525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326527 : Forces 13 101 13 [1,7,0,0,9,0,4,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step392783 : Forces 13 101 14 [1,7,12,0,9,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step442663 : Forces 13 101 16 [1,7,12,13,9,0,4,6,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442664 : Forces 13 101 16 [1,7,12,13,9,15,4,6,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step442665 : Forces 13 101 16 [1,7,12,13,9,0,4,6,15,11,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step427437 : Forces 13 101 15 [1,7,12,13,9,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step442663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442664⟩, True.intro⟩, True.intro⟩, step442665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392784 : Forces 13 101 14 [1,7,12,13,9,0,4,6,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427437
  decide +kernel

theorem step392785 : Forces 13 101 14 [1,7,12,0,9,13,4,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step392786 : Forces 13 101 14 [1,7,12,0,9,0,4,6,13,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step326528 : Forces 13 101 13 [1,7,12,0,9,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step392784⟩, True.intro⟩, step392785⟩, True.intro⟩, True.intro⟩, step392786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392787 : Forces 13 101 14 [1,7,0,12,9,0,4,6,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step392788 : Forces 13 101 14 [1,7,13,12,9,0,4,6,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step392789 : Forces 13 101 14 [1,7,0,12,9,13,4,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step392790 : Forces 13 101 14 [1,7,0,12,9,0,4,6,13,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step326529 : Forces 13 101 13 [1,7,0,12,9,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step392787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392788⟩, True.intro⟩, True.intro⟩, step392789⟩, True.intro⟩, True.intro⟩, step392790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326530 : Forces 13 101 13 [1,7,0,0,9,12,4,6,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326531 : Forces 13 101 13 [1,7,0,0,9,0,4,6,12,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step231933 : Forces 13 101 12 [1,7,0,0,9,0,4,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step326527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326528⟩, step326529⟩, True.intro⟩, step326530⟩, True.intro⟩, True.intro⟩, step326531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151805 : Forces 13 101 11 [1,7,0,0,9,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231929⟩, step231930⟩, True.intro⟩, step231931⟩, True.intro⟩, True.intro⟩, step231932⟩, step231933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89229 : Forces 13 101 10 [1,7,0,0,9,0,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151805
  decide +kernel

theorem step231934 : Forces 13 101 12 [1,7,0,0,0,9,4,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step231935 : Forces 13 101 12 [1,7,11,0,0,9,4,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step326532 : Forces 13 101 13 [1,7,0,11,0,9,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step326533 : Forces 13 101 13 [1,7,12,11,0,9,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step427438 : Forces 13 101 15 [1,7,0,11,12,9,4,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step427439 : Forces 13 101 15 [1,7,14,11,12,9,4,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step442666 : Forces 13 101 16 [1,7,0,11,12,9,4,6,14,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442667 : Forces 13 101 16 [1,7,15,11,12,9,4,6,14,0,3,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step442668 : Forces 13 101 16 [1,7,0,11,12,9,4,6,14,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step427440 : Forces 13 101 15 [1,7,0,11,12,9,4,6,14,0,3,2] [] Required := by
  refine splitGap ?_ step442666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427441 : Forces 13 101 15 [1,7,0,11,12,9,4,6,0,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392791 : Forces 13 101 14 [1,7,0,11,12,9,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step427438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427440⟩, step427441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326534 : Forces 13 101 13 [1,7,0,11,12,9,4,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392791
  decide +kernel

theorem step427442 : Forces 13 101 15 [1,7,0,11,0,9,4,6,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427443 : Forces 13 101 15 [1,7,14,11,0,9,4,6,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step442669 : Forces 13 101 16 [1,7,0,11,14,9,4,6,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442670 : Forces 13 101 16 [1,7,15,11,14,9,4,6,12,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step442671 : Forces 13 101 16 [1,7,0,11,14,9,4,6,12,15,3,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step427444 : Forces 13 101 15 [1,7,0,11,14,9,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step442669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427445 : Forces 13 101 15 [1,7,0,11,0,9,4,6,12,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392792 : Forces 13 101 14 [1,7,0,11,0,9,4,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step427442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427443⟩, True.intro⟩, step427444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326535 : Forces 13 101 13 [1,7,0,11,0,9,4,6,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392792
  decide +kernel

theorem step326536 : Forces 13 101 13 [1,7,0,11,0,9,4,6,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step231936 : Forces 13 101 12 [1,7,0,11,0,9,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326533⟩, True.intro⟩, step326534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326535⟩, step326536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326537 : Forces 13 101 13 [1,7,0,0,11,9,4,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step326538 : Forces 13 101 13 [1,7,12,0,11,9,4,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step427446 : Forces 13 101 15 [1,7,0,12,11,9,4,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step427447 : Forces 13 101 15 [1,7,14,12,11,9,4,6,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a04a4e),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step427448 : Forces 13 101 15 [1,7,0,12,11,9,4,6,14,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step427449 : Forces 13 101 15 [1,7,0,12,11,9,4,6,0,14,3,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step392793 : Forces 13 101 14 [1,7,0,12,11,9,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step427446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427448⟩, step427449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326539 : Forces 13 101 13 [1,7,0,12,11,9,4,6,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step392793
  decide +kernel

theorem step326540 : Forces 13 101 13 [1,7,0,0,11,9,4,6,12,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326541 : Forces 13 101 13 [1,7,0,0,11,9,4,6,0,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x992940b1c318818c2),(1,p 0x1325281218c6)] ?_
  decide +kernel

theorem step231937 : Forces 13 101 12 [1,7,0,0,11,9,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step326537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326538⟩, step326539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326540⟩, step326541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231938 : Forces 13 101 12 [1,7,0,0,0,9,4,6,11,0,3,2] [] Required := by
  refine priced 10002 [(741,p 0xc98a48c520628e44f2c418820c2),(370,p 0x62942c91c318818c2),(3704,p 0x59218c6)] ?_
  decide +kernel

theorem step231939 : Forces 13 101 12 [1,7,0,0,0,9,4,6,0,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x264a5034b1c318818c2),(1,p 0x4c94a059218c6)] ?_
  decide +kernel

theorem step151806 : Forces 13 101 11 [1,7,0,0,0,9,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step231934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231935⟩, step231936⟩, step231937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231938⟩, step231939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89230 : Forces 13 101 10 [1,7,0,0,0,9,4,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151806
  decide +kernel

theorem step231940 : Forces 13 101 12 [1,7,0,0,0,0,4,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step231941 : Forces 13 101 12 [1,7,11,0,0,0,4,6,9,0,3,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step326542 : Forces 13 101 13 [1,7,0,11,0,0,4,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step326543 : Forces 13 101 13 [1,7,12,11,0,0,4,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step326544 : Forces 13 101 13 [1,7,0,11,12,0,4,6,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c931441882c518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step392794 : Forces 13 101 14 [1,7,0,11,0,12,4,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step392795 : Forces 13 101 14 [1,7,13,11,0,12,4,6,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step392796 : Forces 13 101 14 [1,7,0,11,13,12,4,6,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e2c418820c2)] ?_
  decide +kernel

theorem step392797 : Forces 13 101 14 [1,7,0,11,0,12,4,6,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step326545 : Forces 13 101 13 [1,7,0,11,0,12,4,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step392794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step392795⟩, True.intro⟩, step392796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step392797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326546 : Forces 13 101 13 [1,7,0,11,0,0,4,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step231942 : Forces 13 101 12 [1,7,0,11,0,0,4,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step326542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326543⟩, True.intro⟩, step326544⟩, step326545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231943 : Forces 13 101 12 [1,7,0,0,11,0,4,6,9,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992628f2c518828c2),(1667,p 0x18c61218c6)] ?_
  decide +kernel

theorem step231944 : Forces 13 101 12 [1,7,0,0,0,11,4,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step231945 : Forces 13 101 12 [1,7,0,0,0,0,4,6,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step151807 : Forces 13 101 11 [1,7,0,0,0,0,4,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step231940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231941⟩, step231942⟩, step231943⟩, step231944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89231 : Forces 13 101 10 [1,7,0,0,0,0,4,6,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step151807
  decide +kernel

theorem step89232 : Forces 13 101 10 [1,7,0,0,0,0,4,6,0,9,3,2] [] Required := by
  refine priced 10005 [(556,p 0x19312818939144f2c518828c2),(555,p 0x94a479648e18c4),(2222,p 0x25291e59218c6),(556,p 0x94a459218c6),(1111,p 0x59218c6)] ?_
  decide +kernel

theorem step42958 : Forces 13 101 9 [1,7,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step89226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89227⟩, step89228⟩, step89229⟩, step89230⟩, True.intro⟩, True.intro⟩, step89231⟩, step89232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19278 : Forces 13 101 8 [1,7,0,0,0,0,4,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42958
  decide +kernel

end Pure13L101
