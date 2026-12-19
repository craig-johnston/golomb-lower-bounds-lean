import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95742 : Forces 13 101 10 [3,1,0,0,0,0,5,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step95743 : Forces 13 101 10 [3,1,9,0,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step160318 : Forces 13 101 11 [3,1,0,9,0,0,5,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160319 : Forces 13 101 11 [3,1,10,9,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step244751 : Forces 13 101 12 [3,1,0,9,10,0,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244752 : Forces 13 101 12 [3,1,11,9,10,0,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399596 : Forces 13 101 14 [3,1,0,9,10,11,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399597 : Forces 13 101 14 [3,1,13,9,10,11,5,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step430442 : Forces 13 101 15 [3,1,0,9,10,11,5,7,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430443 : Forces 13 101 15 [3,1,14,9,10,11,5,7,13,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step430444 : Forces 13 101 15 [3,1,0,9,10,11,5,7,13,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step399598 : Forces 13 101 14 [3,1,0,9,10,11,5,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step430442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399599 : Forces 13 101 14 [3,1,0,9,10,11,5,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340809 : Forces 13 101 13 [3,1,0,9,10,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step399596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399598⟩, step399599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244753 : Forces 13 101 12 [3,1,0,9,10,11,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340809
  decide +kernel

theorem step399600 : Forces 13 101 14 [3,1,0,9,10,0,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399601 : Forces 13 101 14 [3,1,13,9,10,0,5,7,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step399602 : Forces 13 101 14 [3,1,0,9,10,13,5,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step399603 : Forces 13 101 14 [3,1,0,9,10,0,5,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340810 : Forces 13 101 13 [3,1,0,9,10,0,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step399600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399601⟩, True.intro⟩, True.intro⟩, step399602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244754 : Forces 13 101 12 [3,1,0,9,10,0,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340810
  decide +kernel

theorem step244755 : Forces 13 101 12 [3,1,0,9,10,0,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160320 : Forces 13 101 11 [3,1,0,9,10,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step244751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244752⟩, True.intro⟩, True.intro⟩, step244753⟩, True.intro⟩, True.intro⟩, step244754⟩, step244755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244756 : Forces 13 101 12 [3,1,0,9,0,10,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244757 : Forces 13 101 12 [3,1,11,9,0,10,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399604 : Forces 13 101 14 [3,1,0,9,11,10,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399605 : Forces 13 101 14 [3,1,13,9,11,10,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step399606 : Forces 13 101 14 [3,1,0,9,11,10,5,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step399607 : Forces 13 101 14 [3,1,0,9,11,10,5,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340811 : Forces 13 101 13 [3,1,0,9,11,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step399604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399606⟩, step399607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244758 : Forces 13 101 12 [3,1,0,9,11,10,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340811
  decide +kernel

theorem step399608 : Forces 13 101 14 [3,1,0,9,0,10,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399609 : Forces 13 101 14 [3,1,13,9,0,10,5,7,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step399610 : Forces 13 101 14 [3,1,0,9,13,10,5,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step430445 : Forces 13 101 15 [3,1,0,9,0,10,5,7,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430446 : Forces 13 101 15 [3,1,14,9,0,10,5,7,11,13,6,2] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step430447 : Forces 13 101 15 [3,1,0,9,14,10,5,7,11,13,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step399611 : Forces 13 101 14 [3,1,0,9,0,10,5,7,11,13,6,2] [] Required := by
  refine splitGap ?_ step430445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430446⟩, True.intro⟩, step430447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340812 : Forces 13 101 13 [3,1,0,9,0,10,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step399608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399609⟩, True.intro⟩, step399610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244759 : Forces 13 101 12 [3,1,0,9,0,10,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340812
  decide +kernel

theorem step399612 : Forces 13 101 14 [3,1,0,9,0,10,5,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399613 : Forces 13 101 14 [3,1,13,9,0,10,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399614 : Forces 13 101 14 [3,1,0,9,13,10,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step430448 : Forces 13 101 15 [3,1,0,9,0,10,5,7,13,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step430449 : Forces 13 101 15 [3,1,14,9,0,10,5,7,13,11,6,2] [] Required := by
  refine collision 1 4 8 10 24 ?_
  decide +kernel

theorem step430450 : Forces 13 101 15 [3,1,0,9,14,10,5,7,13,11,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step399615 : Forces 13 101 14 [3,1,0,9,0,10,5,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step430448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430449⟩, True.intro⟩, step430450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340813 : Forces 13 101 13 [3,1,0,9,0,10,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step399612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399613⟩, True.intro⟩, step399614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244760 : Forces 13 101 12 [3,1,0,9,0,10,5,7,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step340813
  decide +kernel

theorem step160321 : Forces 13 101 11 [3,1,0,9,0,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step244756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244757⟩, True.intro⟩, step244758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244759⟩, step244760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244761 : Forces 13 101 12 [3,1,0,9,0,0,5,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244762 : Forces 13 101 12 [3,1,11,9,0,0,5,7,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399616 : Forces 13 101 14 [3,1,0,9,11,0,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399617 : Forces 13 101 14 [3,1,13,9,11,0,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step430451 : Forces 13 101 15 [3,1,0,9,11,13,5,7,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430452 : Forces 13 101 15 [3,1,14,9,11,13,5,7,10,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step430453 : Forces 13 101 15 [3,1,0,9,11,13,5,7,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step399618 : Forces 13 101 14 [3,1,0,9,11,13,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step430451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399619 : Forces 13 101 14 [3,1,0,9,11,0,5,7,10,13,6,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step340814 : Forces 13 101 13 [3,1,0,9,11,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step399616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399617⟩, True.intro⟩, True.intro⟩, step399618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244763 : Forces 13 101 12 [3,1,0,9,11,0,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340814
  decide +kernel

theorem step399620 : Forces 13 101 14 [3,1,0,9,0,11,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399621 : Forces 13 101 14 [3,1,13,9,0,11,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399622 : Forces 13 101 14 [3,1,0,9,13,11,5,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step399623 : Forces 13 101 14 [3,1,0,9,0,11,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step340815 : Forces 13 101 13 [3,1,0,9,0,11,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step399620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399621⟩, True.intro⟩, step399622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244764 : Forces 13 101 12 [3,1,0,9,0,11,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340815
  decide +kernel

theorem step244765 : Forces 13 101 12 [3,1,0,9,0,0,5,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160322 : Forces 13 101 11 [3,1,0,9,0,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step244761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244762⟩, True.intro⟩, step244763⟩, step244764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244766 : Forces 13 101 12 [3,1,0,9,0,0,5,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244767 : Forces 13 101 12 [3,1,11,9,0,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399624 : Forces 13 101 14 [3,1,0,9,11,0,5,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399625 : Forces 13 101 14 [3,1,13,9,11,0,5,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step399626 : Forces 13 101 14 [3,1,0,9,11,13,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step399627 : Forces 13 101 14 [3,1,0,9,11,0,5,7,13,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step340816 : Forces 13 101 13 [3,1,0,9,11,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step399624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399625⟩, True.intro⟩, True.intro⟩, step399626⟩, True.intro⟩, True.intro⟩, step399627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244768 : Forces 13 101 12 [3,1,0,9,11,0,5,7,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step340816
  decide +kernel

theorem step244769 : Forces 13 101 12 [3,1,0,9,0,11,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step244770 : Forces 13 101 12 [3,1,0,9,0,0,5,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step160323 : Forces 13 101 11 [3,1,0,9,0,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step244766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244767⟩, True.intro⟩, step244768⟩, step244769⟩, True.intro⟩, True.intro⟩, step244770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95744 : Forces 13 101 10 [3,1,0,9,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step160318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160319⟩, True.intro⟩, step160320⟩, step160321⟩, True.intro⟩, True.intro⟩, step160322⟩, step160323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160324 : Forces 13 101 11 [3,1,0,0,9,0,5,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160325 : Forces 13 101 11 [3,1,10,0,9,0,5,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step244771 : Forces 13 101 12 [3,1,0,10,9,0,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244772 : Forces 13 101 12 [3,1,11,10,9,0,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399628 : Forces 13 101 14 [3,1,0,10,9,11,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399629 : Forces 13 101 14 [3,1,13,10,9,11,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step399630 : Forces 13 101 14 [3,1,0,10,9,11,5,7,13,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step399631 : Forces 13 101 14 [3,1,0,10,9,11,5,7,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340817 : Forces 13 101 13 [3,1,0,10,9,11,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step399628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399630⟩, step399631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244773 : Forces 13 101 12 [3,1,0,10,9,11,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340817
  decide +kernel

theorem step399632 : Forces 13 101 14 [3,1,0,10,9,0,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399633 : Forces 13 101 14 [3,1,13,10,9,0,5,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step399634 : Forces 13 101 14 [3,1,0,10,9,13,5,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step399635 : Forces 13 101 14 [3,1,0,10,9,0,5,7,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340818 : Forces 13 101 13 [3,1,0,10,9,0,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step399632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399633⟩, True.intro⟩, True.intro⟩, step399634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244774 : Forces 13 101 12 [3,1,0,10,9,0,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340818
  decide +kernel

theorem step244775 : Forces 13 101 12 [3,1,0,10,9,0,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160326 : Forces 13 101 11 [3,1,0,10,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step244771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244772⟩, True.intro⟩, True.intro⟩, step244773⟩, True.intro⟩, True.intro⟩, step244774⟩, step244775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244776 : Forces 13 101 12 [3,1,0,0,9,10,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244777 : Forces 13 101 12 [3,1,11,0,9,10,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399636 : Forces 13 101 14 [3,1,0,11,9,10,5,7,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step399637 : Forces 13 101 14 [3,1,13,11,9,10,5,7,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step399638 : Forces 13 101 14 [3,1,0,11,9,10,5,7,13,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step399639 : Forces 13 101 14 [3,1,0,11,9,10,5,7,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340819 : Forces 13 101 13 [3,1,0,11,9,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step399636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399638⟩, step399639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244778 : Forces 13 101 12 [3,1,0,11,9,10,5,7,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340819
  decide +kernel

theorem step399640 : Forces 13 101 14 [3,1,0,0,9,10,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399641 : Forces 13 101 14 [3,1,13,0,9,10,5,7,11,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step399642 : Forces 13 101 14 [3,1,0,13,9,10,5,7,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step399643 : Forces 13 101 14 [3,1,0,0,9,10,5,7,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340820 : Forces 13 101 13 [3,1,0,0,9,10,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step399640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399641⟩, step399642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244779 : Forces 13 101 12 [3,1,0,0,9,10,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340820
  decide +kernel

theorem step244780 : Forces 13 101 12 [3,1,0,0,9,10,5,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160327 : Forces 13 101 11 [3,1,0,0,9,10,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step244776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244777⟩, step244778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244779⟩, step244780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244781 : Forces 13 101 12 [3,1,0,0,9,0,5,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step244782 : Forces 13 101 12 [3,1,11,0,9,0,5,7,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399644 : Forces 13 101 14 [3,1,0,11,9,0,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step399645 : Forces 13 101 14 [3,1,13,11,9,0,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399646 : Forces 13 101 14 [3,1,0,11,9,13,5,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step399647 : Forces 13 101 14 [3,1,0,11,9,0,5,7,10,13,6,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step340821 : Forces 13 101 13 [3,1,0,11,9,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step399644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399645⟩, True.intro⟩, True.intro⟩, step399646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244783 : Forces 13 101 12 [3,1,0,11,9,0,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340821
  decide +kernel

theorem step399648 : Forces 13 101 14 [3,1,0,0,9,11,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399649 : Forces 13 101 14 [3,1,13,0,9,11,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399650 : Forces 13 101 14 [3,1,0,13,9,11,5,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step399651 : Forces 13 101 14 [3,1,0,0,9,11,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step340822 : Forces 13 101 13 [3,1,0,0,9,11,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step399648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399649⟩, step399650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244784 : Forces 13 101 12 [3,1,0,0,9,11,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340822
  decide +kernel

theorem step244785 : Forces 13 101 12 [3,1,0,0,9,0,5,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160328 : Forces 13 101 11 [3,1,0,0,9,0,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step244781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244782⟩, step244783⟩, True.intro⟩, step244784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244786 : Forces 13 101 12 [3,1,0,0,9,0,5,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244787 : Forces 13 101 12 [3,1,11,0,9,0,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399652 : Forces 13 101 14 [3,1,0,11,9,0,5,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399653 : Forces 13 101 14 [3,1,13,11,9,0,5,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step399654 : Forces 13 101 14 [3,1,0,11,9,13,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step399655 : Forces 13 101 14 [3,1,0,11,9,0,5,7,13,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step340823 : Forces 13 101 13 [3,1,0,11,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step399652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399653⟩, True.intro⟩, True.intro⟩, step399654⟩, True.intro⟩, True.intro⟩, step399655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244788 : Forces 13 101 12 [3,1,0,11,9,0,5,7,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step340823
  decide +kernel

theorem step244789 : Forces 13 101 12 [3,1,0,0,9,11,5,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step244790 : Forces 13 101 12 [3,1,0,0,9,0,5,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step160329 : Forces 13 101 11 [3,1,0,0,9,0,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step244786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244787⟩, step244788⟩, True.intro⟩, step244789⟩, True.intro⟩, True.intro⟩, step244790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95745 : Forces 13 101 10 [3,1,0,0,9,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step160324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160325⟩, step160326⟩, True.intro⟩, step160327⟩, True.intro⟩, True.intro⟩, step160328⟩, step160329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160330 : Forces 13 101 11 [3,1,0,0,0,9,5,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step160331 : Forces 13 101 11 [3,1,10,0,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step244791 : Forces 13 101 12 [3,1,0,10,0,9,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244792 : Forces 13 101 12 [3,1,11,10,0,9,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step244793 : Forces 13 101 12 [3,1,0,10,11,9,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step399656 : Forces 13 101 14 [3,1,0,10,0,9,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399657 : Forces 13 101 14 [3,1,13,10,0,9,5,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step399658 : Forces 13 101 14 [3,1,0,10,13,9,5,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step399659 : Forces 13 101 14 [3,1,0,10,0,9,5,7,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340824 : Forces 13 101 13 [3,1,0,10,0,9,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step399656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399657⟩, True.intro⟩, step399658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244794 : Forces 13 101 12 [3,1,0,10,0,9,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340824
  decide +kernel

theorem step399660 : Forces 13 101 14 [3,1,0,10,0,9,5,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399661 : Forces 13 101 14 [3,1,13,10,0,9,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step443718 : Forces 13 101 16 [3,1,0,10,13,9,5,7,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443719 : Forces 13 101 16 [3,1,15,10,13,9,5,7,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step443720 : Forces 13 101 16 [3,1,0,10,13,9,5,7,15,11,6,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step430454 : Forces 13 101 15 [3,1,0,10,13,9,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step443718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399662 : Forces 13 101 14 [3,1,0,10,13,9,5,7,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step430454
  decide +kernel

theorem step443721 : Forces 13 101 16 [3,1,0,10,0,9,5,7,13,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step443722 : Forces 13 101 16 [3,1,15,10,0,9,5,7,13,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step443723 : Forces 13 101 16 [3,1,0,10,15,9,5,7,13,11,6,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step430455 : Forces 13 101 15 [3,1,0,10,0,9,5,7,13,11,6,2] [] Required := by
  refine splitGap ?_ step443721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443722⟩, True.intro⟩, step443723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399663 : Forces 13 101 14 [3,1,0,10,0,9,5,7,13,11,6,2] [] Required := by
  refine advance 5 7 ?_ step430455
  decide +kernel

theorem step340825 : Forces 13 101 13 [3,1,0,10,0,9,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step399660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399661⟩, True.intro⟩, step399662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244795 : Forces 13 101 12 [3,1,0,10,0,9,5,7,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step340825
  decide +kernel

theorem step160332 : Forces 13 101 11 [3,1,0,10,0,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step244791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244792⟩, True.intro⟩, step244793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244794⟩, step244795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244796 : Forces 13 101 12 [3,1,0,0,10,9,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244797 : Forces 13 101 12 [3,1,11,0,10,9,5,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step244798 : Forces 13 101 12 [3,1,0,11,10,9,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step399664 : Forces 13 101 14 [3,1,0,0,10,9,5,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399665 : Forces 13 101 14 [3,1,13,0,10,9,5,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step399666 : Forces 13 101 14 [3,1,0,13,10,9,5,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step399667 : Forces 13 101 14 [3,1,0,0,10,9,5,7,11,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340826 : Forces 13 101 13 [3,1,0,0,10,9,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step399664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399665⟩, step399666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244799 : Forces 13 101 12 [3,1,0,0,10,9,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340826
  decide +kernel

theorem step244800 : Forces 13 101 12 [3,1,0,0,10,9,5,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160333 : Forces 13 101 11 [3,1,0,0,10,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step244796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244797⟩, step244798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244799⟩, step244800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244801 : Forces 13 101 12 [3,1,0,0,0,9,5,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step244802 : Forces 13 101 12 [3,1,11,0,0,9,5,7,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399668 : Forces 13 101 14 [3,1,0,11,0,9,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399669 : Forces 13 101 14 [3,1,13,11,0,9,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399670 : Forces 13 101 14 [3,1,0,11,13,9,5,7,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step399671 : Forces 13 101 14 [3,1,0,11,0,9,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340827 : Forces 13 101 13 [3,1,0,11,0,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step399668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399669⟩, True.intro⟩, step399670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244803 : Forces 13 101 12 [3,1,0,11,0,9,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340827
  decide +kernel

theorem step399672 : Forces 13 101 14 [3,1,0,0,11,9,5,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step399673 : Forces 13 101 14 [3,1,13,0,11,9,5,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step443724 : Forces 13 101 16 [3,1,0,13,11,9,5,7,10,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443725 : Forces 13 101 16 [3,1,15,13,11,9,5,7,10,0,6,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step443726 : Forces 13 101 16 [3,1,0,13,11,9,5,7,10,15,6,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step430456 : Forces 13 101 15 [3,1,0,13,11,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step443724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399674 : Forces 13 101 14 [3,1,0,13,11,9,5,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step430456
  decide +kernel

theorem step399675 : Forces 13 101 14 [3,1,0,0,11,9,5,7,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step340828 : Forces 13 101 13 [3,1,0,0,11,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step399672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399673⟩, step399674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244804 : Forces 13 101 12 [3,1,0,0,11,9,5,7,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340828
  decide +kernel

theorem step244805 : Forces 13 101 12 [3,1,0,0,0,9,5,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160334 : Forces 13 101 11 [3,1,0,0,0,9,5,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step244801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244802⟩, step244803⟩, step244804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244806 : Forces 13 101 12 [3,1,0,0,0,9,5,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step244807 : Forces 13 101 12 [3,1,11,0,0,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399676 : Forces 13 101 14 [3,1,0,11,0,9,5,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399677 : Forces 13 101 14 [3,1,13,11,0,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step443727 : Forces 13 101 16 [3,1,0,11,13,9,5,7,0,10,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443728 : Forces 13 101 16 [3,1,15,11,13,9,5,7,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step443729 : Forces 13 101 16 [3,1,0,11,13,9,5,7,15,10,6,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step430457 : Forces 13 101 15 [3,1,0,11,13,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step443727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399678 : Forces 13 101 14 [3,1,0,11,13,9,5,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step430457
  decide +kernel

theorem step399679 : Forces 13 101 14 [3,1,0,11,0,9,5,7,13,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step340829 : Forces 13 101 13 [3,1,0,11,0,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step399676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399677⟩, True.intro⟩, step399678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244808 : Forces 13 101 12 [3,1,0,11,0,9,5,7,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step340829
  decide +kernel

theorem step244809 : Forces 13 101 12 [3,1,0,0,11,9,5,7,0,10,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938b1c318818c2),(1666,p 0x992940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step244810 : Forces 13 101 12 [3,1,0,0,0,9,5,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step160335 : Forces 13 101 11 [3,1,0,0,0,9,5,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step244806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244807⟩, step244808⟩, step244809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95746 : Forces 13 101 10 [3,1,0,0,0,9,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step160330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160331⟩, step160332⟩, step160333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160334⟩, step160335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160336 : Forces 13 101 11 [3,1,0,0,0,0,5,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step160337 : Forces 13 101 11 [3,1,10,0,0,0,5,7,9,0,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x64b52489a58841842082102),(1666,p 0xa5287962108)] ?_
  decide +kernel

theorem step244811 : Forces 13 101 12 [3,1,0,10,0,0,5,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244812 : Forces 13 101 12 [3,1,11,10,0,0,5,7,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step244813 : Forces 13 101 12 [3,1,0,10,11,0,5,7,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step244814 : Forces 13 101 12 [3,1,0,10,0,11,5,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244815 : Forces 13 101 12 [3,1,0,10,0,0,5,7,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160338 : Forces 13 101 11 [3,1,0,10,0,0,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step244811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244812⟩, True.intro⟩, step244813⟩, step244814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244816 : Forces 13 101 12 [3,1,0,0,10,0,5,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step244817 : Forces 13 101 12 [3,1,11,0,10,0,5,7,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step244818 : Forces 13 101 12 [3,1,0,11,10,0,5,7,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step244819 : Forces 13 101 12 [3,1,0,0,10,11,5,7,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244820 : Forces 13 101 12 [3,1,0,0,10,0,5,7,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160339 : Forces 13 101 11 [3,1,0,0,10,0,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step244816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244817⟩, step244818⟩, True.intro⟩, step244819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244821 : Forces 13 101 12 [3,1,0,0,0,10,5,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step244822 : Forces 13 101 12 [3,1,11,0,0,10,5,7,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399680 : Forces 13 101 14 [3,1,0,11,0,10,5,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399681 : Forces 13 101 14 [3,1,13,11,0,10,5,7,9,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step430458 : Forces 13 101 15 [3,1,0,11,13,10,5,7,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430459 : Forces 13 101 15 [3,1,14,11,13,10,5,7,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step430460 : Forces 13 101 15 [3,1,0,11,13,10,5,7,9,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step399682 : Forces 13 101 14 [3,1,0,11,13,10,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step430458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399683 : Forces 13 101 14 [3,1,0,11,0,10,5,7,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step340830 : Forces 13 101 13 [3,1,0,11,0,10,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step399680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399681⟩, True.intro⟩, step399682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244823 : Forces 13 101 12 [3,1,0,11,0,10,5,7,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step340830
  decide +kernel

theorem step244824 : Forces 13 101 12 [3,1,0,0,11,10,5,7,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step244825 : Forces 13 101 12 [3,1,0,0,0,10,5,7,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step160340 : Forces 13 101 11 [3,1,0,0,0,10,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step244821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244822⟩, step244823⟩, step244824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160341 : Forces 13 101 11 [3,1,0,0,0,0,5,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step95747 : Forces 13 101 10 [3,1,0,0,0,0,5,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step160336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160337⟩, step160338⟩, step160339⟩, step160340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160342 : Forces 13 101 11 [3,1,0,0,0,0,5,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step160343 : Forces 13 101 11 [3,1,10,0,0,0,5,7,0,9,6,2] [] Required := by
  refine priced 2 [(2,p 0x2529162108)] ?_
  decide +kernel

theorem step244826 : Forces 13 101 12 [3,1,0,10,0,0,5,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244827 : Forces 13 101 12 [3,1,11,10,0,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step399684 : Forces 13 101 14 [3,1,0,10,11,0,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399685 : Forces 13 101 14 [3,1,13,10,11,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430461 : Forces 13 101 15 [3,1,0,10,11,13,5,7,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430462 : Forces 13 101 15 [3,1,14,10,11,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430463 : Forces 13 101 15 [3,1,0,10,11,13,5,7,14,9,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step399686 : Forces 13 101 14 [3,1,0,10,11,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step430461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399687 : Forces 13 101 14 [3,1,0,10,11,0,5,7,13,9,6,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step340831 : Forces 13 101 13 [3,1,0,10,11,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step399684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399685⟩, True.intro⟩, True.intro⟩, step399686⟩, True.intro⟩, True.intro⟩, step399687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244828 : Forces 13 101 12 [3,1,0,10,11,0,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step340831
  decide +kernel

theorem step399688 : Forces 13 101 14 [3,1,0,10,0,11,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399689 : Forces 13 101 14 [3,1,13,10,0,11,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399690 : Forces 13 101 14 [3,1,0,10,13,11,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step399691 : Forces 13 101 14 [3,1,0,10,0,11,5,7,13,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step340832 : Forces 13 101 13 [3,1,0,10,0,11,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step399688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399689⟩, True.intro⟩, step399690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244829 : Forces 13 101 12 [3,1,0,10,0,11,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step340832
  decide +kernel

theorem step244830 : Forces 13 101 12 [3,1,0,10,0,0,5,7,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160344 : Forces 13 101 11 [3,1,0,10,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step244826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244827⟩, True.intro⟩, step244828⟩, step244829⟩, True.intro⟩, True.intro⟩, step244830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244831 : Forces 13 101 12 [3,1,0,0,10,0,5,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244832 : Forces 13 101 12 [3,1,11,0,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step399692 : Forces 13 101 14 [3,1,0,11,10,0,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399693 : Forces 13 101 14 [3,1,13,11,10,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430464 : Forces 13 101 15 [3,1,0,11,10,13,5,7,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430465 : Forces 13 101 15 [3,1,14,11,10,13,5,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430466 : Forces 13 101 15 [3,1,0,11,10,13,5,7,14,9,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step399694 : Forces 13 101 14 [3,1,0,11,10,13,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step430464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399695 : Forces 13 101 14 [3,1,0,11,10,0,5,7,13,9,6,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step340833 : Forces 13 101 13 [3,1,0,11,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step399692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399693⟩, True.intro⟩, True.intro⟩, step399694⟩, True.intro⟩, True.intro⟩, step399695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244833 : Forces 13 101 12 [3,1,0,11,10,0,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step340833
  decide +kernel

theorem step399696 : Forces 13 101 14 [3,1,0,0,10,11,5,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step399697 : Forces 13 101 14 [3,1,13,0,10,11,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step399698 : Forces 13 101 14 [3,1,0,13,10,11,5,7,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step399699 : Forces 13 101 14 [3,1,0,0,10,11,5,7,13,9,6,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step340834 : Forces 13 101 13 [3,1,0,0,10,11,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step399696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399697⟩, step399698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244834 : Forces 13 101 12 [3,1,0,0,10,11,5,7,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step340834
  decide +kernel

theorem step244835 : Forces 13 101 12 [3,1,0,0,10,0,5,7,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160345 : Forces 13 101 11 [3,1,0,0,10,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step244831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244832⟩, step244833⟩, True.intro⟩, step244834⟩, True.intro⟩, True.intro⟩, step244835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160346 : Forces 13 101 11 [3,1,0,0,0,10,5,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step160347 : Forces 13 101 11 [3,1,0,0,0,0,5,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95748 : Forces 13 101 10 [3,1,0,0,0,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step160342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160343⟩, step160344⟩, step160345⟩, step160346⟩, True.intro⟩, True.intro⟩, step160347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46664 : Forces 13 101 9 [3,1,0,0,0,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step95742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95743⟩, step95744⟩, step95745⟩, step95746⟩, True.intro⟩, True.intro⟩, step95747⟩, step95748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20400 : Forces 13 101 8 [3,1,0,0,0,0,5,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46664
  decide +kernel

end Pure13L101
