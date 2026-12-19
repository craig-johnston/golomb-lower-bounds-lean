import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89413 : Forces 13 101 10 [1,6,0,0,0,0,8,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step152134 : Forces 13 101 11 [1,6,9,0,0,0,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step232641 : Forces 13 101 12 [1,6,9,10,0,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step393337 : Forces 13 101 14 [1,6,9,10,11,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393338 : Forces 13 101 14 [1,6,9,10,11,13,8,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step393339 : Forces 13 101 14 [1,6,9,10,11,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step393340 : Forces 13 101 14 [1,6,9,10,11,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327502 : Forces 13 101 13 [1,6,9,10,11,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393338⟩, True.intro⟩, True.intro⟩, step393339⟩, step393340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232642 : Forces 13 101 12 [1,6,9,10,11,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327502
  decide +kernel

theorem step232643 : Forces 13 101 12 [1,6,9,10,0,11,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step232644 : Forces 13 101 12 [1,6,9,10,0,0,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232645 : Forces 13 101 12 [1,6,9,10,0,0,8,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152135 : Forces 13 101 11 [1,6,9,10,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232642⟩, step232643⟩, True.intro⟩, True.intro⟩, step232644⟩, step232645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232646 : Forces 13 101 12 [1,6,9,0,10,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step393341 : Forces 13 101 14 [1,6,9,11,10,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393342 : Forces 13 101 14 [1,6,9,11,10,13,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step427716 : Forces 13 101 15 [1,6,9,11,10,0,8,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427717 : Forces 13 101 15 [1,6,9,11,10,14,8,4,13,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step427718 : Forces 13 101 15 [1,6,9,11,10,0,8,4,13,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step393343 : Forces 13 101 14 [1,6,9,11,10,0,8,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393344 : Forces 13 101 14 [1,6,9,11,10,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327503 : Forces 13 101 13 [1,6,9,11,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393342⟩, True.intro⟩, True.intro⟩, step393343⟩, step393344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232647 : Forces 13 101 12 [1,6,9,11,10,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327503
  decide +kernel

theorem step393345 : Forces 13 101 14 [1,6,9,0,10,11,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step393346 : Forces 13 101 14 [1,6,9,13,10,11,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step427719 : Forces 13 101 15 [1,6,9,0,10,11,8,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427720 : Forces 13 101 15 [1,6,9,14,10,11,8,4,13,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step427721 : Forces 13 101 15 [1,6,9,0,10,11,8,4,13,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393347 : Forces 13 101 14 [1,6,9,0,10,11,8,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393348 : Forces 13 101 14 [1,6,9,0,10,11,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step327504 : Forces 13 101 13 [1,6,9,0,10,11,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393347⟩, step393348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232648 : Forces 13 101 12 [1,6,9,0,10,11,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327504
  decide +kernel

theorem step232649 : Forces 13 101 12 [1,6,9,0,10,0,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232650 : Forces 13 101 12 [1,6,9,0,10,0,8,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152136 : Forces 13 101 11 [1,6,9,0,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232647⟩, True.intro⟩, step232648⟩, True.intro⟩, True.intro⟩, step232649⟩, step232650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232651 : Forces 13 101 12 [1,6,9,0,0,10,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step232652 : Forces 13 101 12 [1,6,9,11,0,10,8,4,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step393349 : Forces 13 101 14 [1,6,9,0,11,10,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step393350 : Forces 13 101 14 [1,6,9,13,11,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step427722 : Forces 13 101 15 [1,6,9,0,11,10,8,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427723 : Forces 13 101 15 [1,6,9,14,11,10,8,4,13,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step427724 : Forces 13 101 15 [1,6,9,0,11,10,8,4,13,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step393351 : Forces 13 101 14 [1,6,9,0,11,10,8,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393352 : Forces 13 101 14 [1,6,9,0,11,10,8,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327505 : Forces 13 101 13 [1,6,9,0,11,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393351⟩, step393352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232653 : Forces 13 101 12 [1,6,9,0,11,10,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327505
  decide +kernel

theorem step232654 : Forces 13 101 12 [1,6,9,0,0,10,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step232655 : Forces 13 101 12 [1,6,9,0,0,10,8,4,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152137 : Forces 13 101 11 [1,6,9,0,0,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232652⟩, step232653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232654⟩, step232655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152138 : Forces 13 101 11 [1,6,9,0,0,0,8,4,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step152139 : Forces 13 101 11 [1,6,9,0,0,0,8,4,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89414 : Forces 13 101 10 [1,6,9,0,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152135⟩, step152136⟩, step152137⟩, True.intro⟩, True.intro⟩, step152138⟩, step152139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152140 : Forces 13 101 11 [1,6,0,9,0,0,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step232656 : Forces 13 101 12 [1,6,10,9,0,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step393353 : Forces 13 101 14 [1,6,10,9,11,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393354 : Forces 13 101 14 [1,6,10,9,11,13,8,4,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step393355 : Forces 13 101 14 [1,6,10,9,11,0,8,4,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step393356 : Forces 13 101 14 [1,6,10,9,11,0,8,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327506 : Forces 13 101 13 [1,6,10,9,11,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393354⟩, True.intro⟩, True.intro⟩, step393355⟩, step393356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232657 : Forces 13 101 12 [1,6,10,9,11,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327506
  decide +kernel

theorem step232658 : Forces 13 101 12 [1,6,10,9,0,11,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step393357 : Forces 13 101 14 [1,6,10,9,0,0,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step427725 : Forces 13 101 15 [1,6,10,9,13,0,8,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427726 : Forces 13 101 15 [1,6,10,9,13,14,8,4,11,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step427727 : Forces 13 101 15 [1,6,10,9,13,0,8,4,11,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step393358 : Forces 13 101 14 [1,6,10,9,13,0,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393359 : Forces 13 101 14 [1,6,10,9,0,13,8,4,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step393360 : Forces 13 101 14 [1,6,10,9,0,0,8,4,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327507 : Forces 13 101 13 [1,6,10,9,0,0,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393358⟩, step393359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232659 : Forces 13 101 12 [1,6,10,9,0,0,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327507
  decide +kernel

theorem step232660 : Forces 13 101 12 [1,6,10,9,0,0,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152141 : Forces 13 101 11 [1,6,10,9,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232657⟩, step232658⟩, True.intro⟩, True.intro⟩, step232659⟩, step232660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232661 : Forces 13 101 12 [1,6,0,9,10,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393361 : Forces 13 101 14 [1,6,11,9,10,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step427728 : Forces 13 101 15 [1,6,11,9,10,13,8,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step427729 : Forces 13 101 15 [1,6,11,9,10,13,8,4,14,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step427730 : Forces 13 101 15 [1,6,11,9,10,13,8,4,0,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393362 : Forces 13 101 14 [1,6,11,9,10,13,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step427728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427729⟩, step427730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393363 : Forces 13 101 14 [1,6,11,9,10,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step393364 : Forces 13 101 14 [1,6,11,9,10,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327508 : Forces 13 101 13 [1,6,11,9,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393362⟩, True.intro⟩, True.intro⟩, step393363⟩, step393364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232662 : Forces 13 101 12 [1,6,11,9,10,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327508
  decide +kernel

theorem step232663 : Forces 13 101 12 [1,6,0,9,10,11,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step393365 : Forces 13 101 14 [1,6,0,9,10,0,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393366 : Forces 13 101 14 [1,6,13,9,10,0,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step393367 : Forces 13 101 14 [1,6,0,9,10,13,8,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step393368 : Forces 13 101 14 [1,6,0,9,10,0,8,4,11,13,3,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step327509 : Forces 13 101 13 [1,6,0,9,10,0,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393366⟩, True.intro⟩, True.intro⟩, step393367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232664 : Forces 13 101 12 [1,6,0,9,10,0,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327509
  decide +kernel

theorem step393369 : Forces 13 101 14 [1,6,0,9,10,0,8,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393370 : Forces 13 101 14 [1,6,13,9,10,0,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step442776 : Forces 13 101 16 [1,6,0,9,10,13,8,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442777 : Forces 13 101 16 [1,6,15,9,10,13,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step442778 : Forces 13 101 16 [1,6,0,9,10,13,8,4,15,11,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step427731 : Forces 13 101 15 [1,6,0,9,10,13,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393371 : Forces 13 101 14 [1,6,0,9,10,13,8,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427731
  decide +kernel

theorem step393372 : Forces 13 101 14 [1,6,0,9,10,0,8,4,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step327510 : Forces 13 101 13 [1,6,0,9,10,0,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step393369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393370⟩, True.intro⟩, True.intro⟩, step393371⟩, True.intro⟩, True.intro⟩, step393372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232665 : Forces 13 101 12 [1,6,0,9,10,0,8,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step327510
  decide +kernel

theorem step152142 : Forces 13 101 11 [1,6,0,9,10,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232662⟩, True.intro⟩, True.intro⟩, step232663⟩, True.intro⟩, True.intro⟩, step232664⟩, step232665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232666 : Forces 13 101 12 [1,6,0,9,0,10,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232667 : Forces 13 101 12 [1,6,11,9,0,10,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step393373 : Forces 13 101 14 [1,6,0,9,11,10,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393374 : Forces 13 101 14 [1,6,13,9,11,10,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step427732 : Forces 13 101 15 [1,6,0,9,11,10,8,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427733 : Forces 13 101 15 [1,6,14,9,11,10,8,4,13,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step427734 : Forces 13 101 15 [1,6,0,9,11,10,8,4,13,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step393375 : Forces 13 101 14 [1,6,0,9,11,10,8,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393376 : Forces 13 101 14 [1,6,0,9,11,10,8,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327511 : Forces 13 101 13 [1,6,0,9,11,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393375⟩, step393376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232668 : Forces 13 101 12 [1,6,0,9,11,10,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327511
  decide +kernel

theorem step393377 : Forces 13 101 14 [1,6,0,9,0,10,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393378 : Forces 13 101 14 [1,6,13,9,0,10,8,4,11,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step393379 : Forces 13 101 14 [1,6,0,9,13,10,8,4,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step393380 : Forces 13 101 14 [1,6,0,9,0,10,8,4,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327512 : Forces 13 101 13 [1,6,0,9,0,10,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393378⟩, True.intro⟩, step393379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232669 : Forces 13 101 12 [1,6,0,9,0,10,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327512
  decide +kernel

theorem step393381 : Forces 13 101 14 [1,6,0,9,0,10,8,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step393382 : Forces 13 101 14 [1,6,13,9,0,10,8,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step393383 : Forces 13 101 14 [1,6,0,9,13,10,8,4,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step393384 : Forces 13 101 14 [1,6,0,9,0,10,8,4,13,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step327513 : Forces 13 101 13 [1,6,0,9,0,10,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step393381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393382⟩, True.intro⟩, step393383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232670 : Forces 13 101 12 [1,6,0,9,0,10,8,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step327513
  decide +kernel

theorem step152143 : Forces 13 101 11 [1,6,0,9,0,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232667⟩, True.intro⟩, step232668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232669⟩, step232670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232671 : Forces 13 101 12 [1,6,0,9,0,0,8,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step393385 : Forces 13 101 14 [1,6,11,9,0,0,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step393386 : Forces 13 101 14 [1,6,11,9,13,0,8,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step442779 : Forces 13 101 16 [1,6,11,9,0,13,8,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442780 : Forces 13 101 16 [1,6,11,9,15,13,8,4,10,0,3,2] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step442781 : Forces 13 101 16 [1,6,11,9,0,13,8,4,10,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step427735 : Forces 13 101 15 [1,6,11,9,0,13,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393387 : Forces 13 101 14 [1,6,11,9,0,13,8,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427735
  decide +kernel

theorem step393388 : Forces 13 101 14 [1,6,11,9,0,0,8,4,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327514 : Forces 13 101 13 [1,6,11,9,0,0,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393386⟩, step393387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232672 : Forces 13 101 12 [1,6,11,9,0,0,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327514
  decide +kernel

theorem step393389 : Forces 13 101 14 [1,6,0,9,11,0,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393390 : Forces 13 101 14 [1,6,13,9,11,0,8,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step442782 : Forces 13 101 16 [1,6,0,9,11,13,8,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442783 : Forces 13 101 16 [1,6,15,9,11,13,8,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step442784 : Forces 13 101 16 [1,6,0,9,11,13,8,4,10,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step427736 : Forces 13 101 15 [1,6,0,9,11,13,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393391 : Forces 13 101 14 [1,6,0,9,11,13,8,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427736
  decide +kernel

theorem step393392 : Forces 13 101 14 [1,6,0,9,11,0,8,4,10,13,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step327515 : Forces 13 101 13 [1,6,0,9,11,0,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393390⟩, True.intro⟩, True.intro⟩, step393391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232673 : Forces 13 101 12 [1,6,0,9,11,0,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327515
  decide +kernel

theorem step393393 : Forces 13 101 14 [1,6,0,9,0,11,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393394 : Forces 13 101 14 [1,6,13,9,0,11,8,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step393395 : Forces 13 101 14 [1,6,0,9,13,11,8,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step393396 : Forces 13 101 14 [1,6,0,9,0,11,8,4,10,13,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step327516 : Forces 13 101 13 [1,6,0,9,0,11,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393394⟩, True.intro⟩, step393395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232674 : Forces 13 101 12 [1,6,0,9,0,11,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327516
  decide +kernel

theorem step232675 : Forces 13 101 12 [1,6,0,9,0,0,8,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152144 : Forces 13 101 11 [1,6,0,9,0,0,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232672⟩, True.intro⟩, step232673⟩, step232674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152145 : Forces 13 101 11 [1,6,0,9,0,0,8,4,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step89415 : Forces 13 101 10 [1,6,0,9,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152141⟩, True.intro⟩, step152142⟩, step152143⟩, True.intro⟩, True.intro⟩, step152144⟩, step152145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152146 : Forces 13 101 11 [1,6,0,0,9,0,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step232676 : Forces 13 101 12 [1,6,10,0,9,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step393397 : Forces 13 101 14 [1,6,10,11,9,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393398 : Forces 13 101 14 [1,6,10,11,9,13,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step393399 : Forces 13 101 14 [1,6,10,11,9,0,8,4,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step393400 : Forces 13 101 14 [1,6,10,11,9,0,8,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327517 : Forces 13 101 13 [1,6,10,11,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393398⟩, True.intro⟩, True.intro⟩, step393399⟩, step393400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232677 : Forces 13 101 12 [1,6,10,11,9,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327517
  decide +kernel

theorem step393401 : Forces 13 101 14 [1,6,10,0,9,11,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step393402 : Forces 13 101 14 [1,6,10,13,9,11,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step393403 : Forces 13 101 14 [1,6,10,0,9,11,8,4,13,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step393404 : Forces 13 101 14 [1,6,10,0,9,11,8,4,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327518 : Forces 13 101 13 [1,6,10,0,9,11,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393403⟩, step393404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232678 : Forces 13 101 12 [1,6,10,0,9,11,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327518
  decide +kernel

theorem step393405 : Forces 13 101 14 [1,6,10,0,9,0,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393406 : Forces 13 101 14 [1,6,10,13,9,0,8,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step427737 : Forces 13 101 15 [1,6,10,0,9,13,8,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step427738 : Forces 13 101 15 [1,6,10,14,9,13,8,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step427739 : Forces 13 101 15 [1,6,10,0,9,13,8,4,11,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step393407 : Forces 13 101 14 [1,6,10,0,9,13,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393408 : Forces 13 101 14 [1,6,10,0,9,0,8,4,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step327519 : Forces 13 101 13 [1,6,10,0,9,0,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393406⟩, True.intro⟩, step393407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232679 : Forces 13 101 12 [1,6,10,0,9,0,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327519
  decide +kernel

theorem step232680 : Forces 13 101 12 [1,6,10,0,9,0,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152147 : Forces 13 101 11 [1,6,10,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232677⟩, True.intro⟩, step232678⟩, True.intro⟩, True.intro⟩, step232679⟩, step232680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232681 : Forces 13 101 12 [1,6,0,10,9,0,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393409 : Forces 13 101 14 [1,6,11,10,9,0,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step393410 : Forces 13 101 14 [1,6,11,10,9,13,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step393411 : Forces 13 101 14 [1,6,11,10,9,0,8,4,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step393412 : Forces 13 101 14 [1,6,11,10,9,0,8,4,0,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327520 : Forces 13 101 13 [1,6,11,10,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393410⟩, True.intro⟩, True.intro⟩, step393411⟩, step393412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232682 : Forces 13 101 12 [1,6,11,10,9,0,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327520
  decide +kernel

theorem step232683 : Forces 13 101 12 [1,6,0,10,9,11,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step393413 : Forces 13 101 14 [1,6,0,10,9,0,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393414 : Forces 13 101 14 [1,6,13,10,9,0,8,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step427740 : Forces 13 101 15 [1,6,0,10,9,13,8,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427741 : Forces 13 101 15 [1,6,14,10,9,13,8,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step427742 : Forces 13 101 15 [1,6,0,10,9,13,8,4,11,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step393415 : Forces 13 101 14 [1,6,0,10,9,13,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step427740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393416 : Forces 13 101 14 [1,6,0,10,9,0,8,4,11,13,3,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step327521 : Forces 13 101 13 [1,6,0,10,9,0,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393414⟩, True.intro⟩, True.intro⟩, step393415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232684 : Forces 13 101 12 [1,6,0,10,9,0,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327521
  decide +kernel

theorem step393417 : Forces 13 101 14 [1,6,0,10,9,0,8,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step393418 : Forces 13 101 14 [1,6,13,10,9,0,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step442785 : Forces 13 101 16 [1,6,0,10,9,13,8,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442786 : Forces 13 101 16 [1,6,15,10,9,13,8,4,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step442787 : Forces 13 101 16 [1,6,0,10,9,13,8,4,15,11,3,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step427743 : Forces 13 101 15 [1,6,0,10,9,13,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393419 : Forces 13 101 14 [1,6,0,10,9,13,8,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427743
  decide +kernel

theorem step393420 : Forces 13 101 14 [1,6,0,10,9,0,8,4,13,11,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step327522 : Forces 13 101 13 [1,6,0,10,9,0,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step393417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393418⟩, True.intro⟩, True.intro⟩, step393419⟩, True.intro⟩, True.intro⟩, step393420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232685 : Forces 13 101 12 [1,6,0,10,9,0,8,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step327522
  decide +kernel

theorem step152148 : Forces 13 101 11 [1,6,0,10,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232682⟩, True.intro⟩, True.intro⟩, step232683⟩, True.intro⟩, True.intro⟩, step232684⟩, step232685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232686 : Forces 13 101 12 [1,6,0,0,9,10,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step232687 : Forces 13 101 12 [1,6,11,0,9,10,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step393421 : Forces 13 101 14 [1,6,0,11,9,10,8,4,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step393422 : Forces 13 101 14 [1,6,13,11,9,10,8,4,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step427744 : Forces 13 101 15 [1,6,0,11,9,10,8,4,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step427745 : Forces 13 101 15 [1,6,14,11,9,10,8,4,13,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step427746 : Forces 13 101 15 [1,6,0,11,9,10,8,4,13,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393423 : Forces 13 101 14 [1,6,0,11,9,10,8,4,13,0,3,2] [] Required := by
  refine splitGap ?_ step427744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393424 : Forces 13 101 14 [1,6,0,11,9,10,8,4,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327523 : Forces 13 101 13 [1,6,0,11,9,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step393421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393423⟩, step393424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232688 : Forces 13 101 12 [1,6,0,11,9,10,8,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327523
  decide +kernel

theorem step393425 : Forces 13 101 14 [1,6,0,0,9,10,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393426 : Forces 13 101 14 [1,6,13,0,9,10,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step393427 : Forces 13 101 14 [1,6,0,13,9,10,8,4,11,0,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step393428 : Forces 13 101 14 [1,6,0,0,9,10,8,4,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step327524 : Forces 13 101 13 [1,6,0,0,9,10,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393426⟩, step393427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232689 : Forces 13 101 12 [1,6,0,0,9,10,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327524
  decide +kernel

theorem step393429 : Forces 13 101 14 [1,6,0,0,9,10,8,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step393430 : Forces 13 101 14 [1,6,13,0,9,10,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step393431 : Forces 13 101 14 [1,6,0,13,9,10,8,4,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step393432 : Forces 13 101 14 [1,6,0,0,9,10,8,4,13,11,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step327525 : Forces 13 101 13 [1,6,0,0,9,10,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step393429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393430⟩, step393431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232690 : Forces 13 101 12 [1,6,0,0,9,10,8,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step327525
  decide +kernel

theorem step152149 : Forces 13 101 11 [1,6,0,0,9,10,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232687⟩, step232688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232689⟩, step232690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232691 : Forces 13 101 12 [1,6,0,0,9,0,8,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step393433 : Forces 13 101 14 [1,6,11,0,9,0,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step393434 : Forces 13 101 14 [1,6,11,13,9,0,8,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step393435 : Forces 13 101 14 [1,6,11,0,9,13,8,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step393436 : Forces 13 101 14 [1,6,11,0,9,0,8,4,10,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step327526 : Forces 13 101 13 [1,6,11,0,9,0,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393434⟩, True.intro⟩, step393435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232692 : Forces 13 101 12 [1,6,11,0,9,0,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327526
  decide +kernel

theorem step393437 : Forces 13 101 14 [1,6,0,11,9,0,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step393438 : Forces 13 101 14 [1,6,13,11,9,0,8,4,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step393439 : Forces 13 101 14 [1,6,0,11,9,13,8,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step393440 : Forces 13 101 14 [1,6,0,11,9,0,8,4,10,13,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step327527 : Forces 13 101 13 [1,6,0,11,9,0,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393438⟩, True.intro⟩, True.intro⟩, step393439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232693 : Forces 13 101 12 [1,6,0,11,9,0,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327527
  decide +kernel

theorem step393441 : Forces 13 101 14 [1,6,0,0,9,11,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393442 : Forces 13 101 14 [1,6,13,0,9,11,8,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step393443 : Forces 13 101 14 [1,6,0,13,9,11,8,4,10,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step393444 : Forces 13 101 14 [1,6,0,0,9,11,8,4,10,13,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step327528 : Forces 13 101 13 [1,6,0,0,9,11,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393442⟩, step393443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232694 : Forces 13 101 12 [1,6,0,0,9,11,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327528
  decide +kernel

theorem step232695 : Forces 13 101 12 [1,6,0,0,9,0,8,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152150 : Forces 13 101 11 [1,6,0,0,9,0,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232692⟩, step232693⟩, True.intro⟩, step232694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152151 : Forces 13 101 11 [1,6,0,0,9,0,8,4,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step89416 : Forces 13 101 10 [1,6,0,0,9,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152147⟩, step152148⟩, True.intro⟩, step152149⟩, True.intro⟩, True.intro⟩, step152150⟩, step152151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152152 : Forces 13 101 11 [1,6,0,0,0,9,8,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step152153 : Forces 13 101 11 [1,6,10,0,0,9,8,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step232696 : Forces 13 101 12 [1,6,0,10,0,9,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step232697 : Forces 13 101 12 [1,6,11,10,0,9,8,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step232698 : Forces 13 101 12 [1,6,0,10,11,9,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step393445 : Forces 13 101 14 [1,6,0,10,0,9,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393446 : Forces 13 101 14 [1,6,13,10,0,9,8,4,11,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step393447 : Forces 13 101 14 [1,6,0,10,13,9,8,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step393448 : Forces 13 101 14 [1,6,0,10,0,9,8,4,11,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step327529 : Forces 13 101 13 [1,6,0,10,0,9,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393446⟩, True.intro⟩, step393447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232699 : Forces 13 101 12 [1,6,0,10,0,9,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327529
  decide +kernel

theorem step393449 : Forces 13 101 14 [1,6,0,10,0,9,8,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step442788 : Forces 13 101 16 [1,6,13,10,0,9,8,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450852 : Forces 13 101 19 [1,6,13,10,15,9,8,4,0,11,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450853 : Forces 13 101 19 [1,6,13,10,15,9,8,4,18,11,3,2] [] Required := by
  refine collision 3 6 8 12 34 ?_
  decide +kernel

theorem step450405 : Forces 13 101 18 [1,6,13,10,15,9,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step450852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448776 : Forces 13 101 17 [1,6,13,10,15,9,8,4,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step450405
  decide +kernel

theorem step442789 : Forces 13 101 16 [1,6,13,10,15,9,8,4,0,11,3,2] [] Required := by
  refine advance 9 12 ?_ step448776
  decide +kernel

theorem step442790 : Forces 13 101 16 [1,6,13,10,0,9,8,4,15,11,3,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step427747 : Forces 13 101 15 [1,6,13,10,0,9,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393450 : Forces 13 101 14 [1,6,13,10,0,9,8,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427747
  decide +kernel

theorem step442791 : Forces 13 101 16 [1,6,0,10,13,9,8,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442792 : Forces 13 101 16 [1,6,15,10,13,9,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442793 : Forces 13 101 16 [1,6,0,10,13,9,8,4,15,11,3,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step427748 : Forces 13 101 15 [1,6,0,10,13,9,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393451 : Forces 13 101 14 [1,6,0,10,13,9,8,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427748
  decide +kernel

theorem step393452 : Forces 13 101 14 [1,6,0,10,0,9,8,4,13,11,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step327530 : Forces 13 101 13 [1,6,0,10,0,9,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step393449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393450⟩, True.intro⟩, step393451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232700 : Forces 13 101 12 [1,6,0,10,0,9,8,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step327530
  decide +kernel

theorem step152154 : Forces 13 101 11 [1,6,0,10,0,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232697⟩, True.intro⟩, step232698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232699⟩, step232700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232701 : Forces 13 101 12 [1,6,0,0,10,9,8,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step232702 : Forces 13 101 12 [1,6,11,0,10,9,8,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step232703 : Forces 13 101 12 [1,6,0,11,10,9,8,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step393453 : Forces 13 101 14 [1,6,0,0,10,9,8,4,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393454 : Forces 13 101 14 [1,6,13,0,10,9,8,4,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step393455 : Forces 13 101 14 [1,6,0,13,10,9,8,4,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step393456 : Forces 13 101 14 [1,6,0,0,10,9,8,4,11,13,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step327531 : Forces 13 101 13 [1,6,0,0,10,9,8,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step393453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393454⟩, step393455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232704 : Forces 13 101 12 [1,6,0,0,10,9,8,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327531
  decide +kernel

theorem step393457 : Forces 13 101 14 [1,6,0,0,10,9,8,4,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step393458 : Forces 13 101 14 [1,6,13,0,10,9,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step442794 : Forces 13 101 16 [1,6,0,13,10,9,8,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step442795 : Forces 13 101 16 [1,6,15,13,10,9,8,4,0,11,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step442796 : Forces 13 101 16 [1,6,0,13,10,9,8,4,15,11,3,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step427749 : Forces 13 101 15 [1,6,0,13,10,9,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393459 : Forces 13 101 14 [1,6,0,13,10,9,8,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step427749
  decide +kernel

theorem step393460 : Forces 13 101 14 [1,6,0,0,10,9,8,4,13,11,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step327532 : Forces 13 101 13 [1,6,0,0,10,9,8,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step393457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393458⟩, step393459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232705 : Forces 13 101 12 [1,6,0,0,10,9,8,4,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step327532
  decide +kernel

theorem step152155 : Forces 13 101 11 [1,6,0,0,10,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step232701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232702⟩, step232703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232704⟩, step232705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232706 : Forces 13 101 12 [1,6,0,0,0,9,8,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step232707 : Forces 13 101 12 [1,6,11,0,0,9,8,4,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step393461 : Forces 13 101 14 [1,6,0,11,0,9,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393462 : Forces 13 101 14 [1,6,13,11,0,9,8,4,10,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step393463 : Forces 13 101 14 [1,6,0,11,13,9,8,4,10,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step393464 : Forces 13 101 14 [1,6,0,11,0,9,8,4,10,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step327533 : Forces 13 101 13 [1,6,0,11,0,9,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393462⟩, True.intro⟩, step393463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232708 : Forces 13 101 12 [1,6,0,11,0,9,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327533
  decide +kernel

theorem step393465 : Forces 13 101 14 [1,6,0,0,11,9,8,4,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393466 : Forces 13 101 14 [1,6,13,0,11,9,8,4,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step442797 : Forces 13 101 16 [1,6,0,13,11,9,8,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442798 : Forces 13 101 16 [1,6,15,13,11,9,8,4,10,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step442799 : Forces 13 101 16 [1,6,0,13,11,9,8,4,10,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step427750 : Forces 13 101 15 [1,6,0,13,11,9,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393467 : Forces 13 101 14 [1,6,0,13,11,9,8,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step427750
  decide +kernel

theorem step393468 : Forces 13 101 14 [1,6,0,0,11,9,8,4,10,13,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step327534 : Forces 13 101 13 [1,6,0,0,11,9,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step393465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393466⟩, step393467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232709 : Forces 13 101 12 [1,6,0,0,11,9,8,4,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327534
  decide +kernel

theorem step232710 : Forces 13 101 12 [1,6,0,0,0,9,8,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152156 : Forces 13 101 11 [1,6,0,0,0,9,8,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step232706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232707⟩, step232708⟩, step232709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152157 : Forces 13 101 11 [1,6,0,0,0,9,8,4,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step89417 : Forces 13 101 10 [1,6,0,0,0,9,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152153⟩, step152154⟩, step152155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152156⟩, step152157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152158 : Forces 13 101 11 [1,6,0,0,0,0,8,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step152159 : Forces 13 101 11 [1,6,10,0,0,0,8,4,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step232711 : Forces 13 101 12 [1,6,0,10,0,0,8,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step232712 : Forces 13 101 12 [1,6,11,10,0,0,8,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step232713 : Forces 13 101 12 [1,6,0,10,11,0,8,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step427751 : Forces 13 101 15 [1,6,0,10,0,11,8,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step427752 : Forces 13 101 15 [1,6,14,10,0,11,8,4,9,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step442800 : Forces 13 101 16 [1,6,0,10,14,11,8,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442801 : Forces 13 101 16 [1,6,15,10,14,11,8,4,9,0,3,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step442802 : Forces 13 101 16 [1,6,0,10,14,11,8,4,9,15,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step427753 : Forces 13 101 15 [1,6,0,10,14,11,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427754 : Forces 13 101 15 [1,6,0,10,0,11,8,4,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step393469 : Forces 13 101 14 [1,6,0,10,0,11,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step427752⟩, True.intro⟩, step427753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327535 : Forces 13 101 13 [1,6,0,10,0,11,8,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393469
  decide +kernel

theorem step232714 : Forces 13 101 12 [1,6,0,10,0,11,8,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327535
  decide +kernel

theorem step232715 : Forces 13 101 12 [1,6,0,10,0,0,8,4,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step152160 : Forces 13 101 11 [1,6,0,10,0,0,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232712⟩, True.intro⟩, step232713⟩, step232714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232716 : Forces 13 101 12 [1,6,0,0,10,0,8,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step427755 : Forces 13 101 15 [1,6,11,0,10,0,8,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step442803 : Forces 13 101 16 [1,6,11,14,10,0,8,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442804 : Forces 13 101 16 [1,6,11,14,10,15,8,4,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step442805 : Forces 13 101 16 [1,6,11,14,10,0,8,4,9,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step427756 : Forces 13 101 15 [1,6,11,14,10,0,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442806 : Forces 13 101 16 [1,6,11,0,10,14,8,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442807 : Forces 13 101 16 [1,6,11,15,10,14,8,4,9,0,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step442808 : Forces 13 101 16 [1,6,11,0,10,14,8,4,9,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step427757 : Forces 13 101 15 [1,6,11,0,10,14,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step427758 : Forces 13 101 15 [1,6,11,0,10,0,8,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step393470 : Forces 13 101 14 [1,6,11,0,10,0,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step427755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step427756⟩, True.intro⟩, step427757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step327536 : Forces 13 101 13 [1,6,11,0,10,0,8,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393470
  decide +kernel

theorem step232717 : Forces 13 101 12 [1,6,11,0,10,0,8,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step327536
  decide +kernel

theorem step232718 : Forces 13 101 12 [1,6,0,11,10,0,8,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step232719 : Forces 13 101 12 [1,6,0,0,10,11,8,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step232720 : Forces 13 101 12 [1,6,0,0,10,0,8,4,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step152161 : Forces 13 101 11 [1,6,0,0,10,0,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step232716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232717⟩, step232718⟩, True.intro⟩, step232719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152162 : Forces 13 101 11 [1,6,0,0,0,10,8,4,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e44d2c418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step152163 : Forces 13 101 11 [1,6,0,0,0,0,8,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89418 : Forces 13 101 10 [1,6,0,0,0,0,8,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152159⟩, step152160⟩, step152161⟩, step152162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89419 : Forces 13 101 10 [1,6,0,0,0,0,8,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step43042 : Forces 13 101 9 [1,6,0,0,0,0,8,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89414⟩, step89415⟩, step89416⟩, step89417⟩, True.intro⟩, True.intro⟩, step89418⟩, step89419⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
