import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step109959 : Forces 13 101 11 [1,5,0,0,9,2,0,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264716 : Forces 13 101 13 [1,5,10,0,9,2,0,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264717 : Forces 13 101 13 [1,5,10,12,9,2,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step264718 : Forces 13 101 13 [1,5,10,0,9,2,12,8,0,0,3,4] [] Required := by
  refine priced 9999 [(370,p 0xcb26250252712930949488e41862083102),(2223,p 0x194c94a02908)] ?_
  decide +kernel

theorem step354695 : Forces 13 101 14 [1,5,10,0,9,2,0,8,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354696 : Forces 13 101 14 [1,5,10,13,9,2,0,8,12,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354697 : Forces 13 101 14 [1,5,10,0,9,2,13,8,12,0,3,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step354698 : Forces 13 101 14 [1,5,10,0,9,2,0,8,12,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264719 : Forces 13 101 13 [1,5,10,0,9,2,0,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step354695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354696⟩, True.intro⟩, True.intro⟩, step354697⟩, True.intro⟩, True.intro⟩, step354698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264720 : Forces 13 101 13 [1,5,10,0,9,2,0,8,0,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176836 : Forces 13 101 12 [1,5,10,0,9,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step264716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264717⟩, True.intro⟩, True.intro⟩, step264718⟩, True.intro⟩, step264719⟩, step264720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109960 : Forces 13 101 11 [1,5,10,0,9,2,0,8,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176836
  decide +kernel

theorem step264721 : Forces 13 101 13 [1,5,0,10,9,2,0,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step264722 : Forces 13 101 13 [1,5,12,10,9,2,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step264723 : Forces 13 101 13 [1,5,0,10,9,2,12,8,0,0,3,4] [] Required := by
  refine priced 9998 [(526,p 0x65931281493894984a4a3c618830c2),(1053,p 0xca64a501c318818c2),(1579,p 0x2a4a52)] ?_
  decide +kernel

theorem step354699 : Forces 13 101 14 [1,5,0,10,9,2,0,8,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354700 : Forces 13 101 14 [1,5,13,10,9,2,0,8,12,0,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step354701 : Forces 13 101 14 [1,5,0,10,9,2,13,8,12,0,3,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step354702 : Forces 13 101 14 [1,5,0,10,9,2,0,8,12,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264724 : Forces 13 101 13 [1,5,0,10,9,2,0,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step354699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354701⟩, True.intro⟩, True.intro⟩, step354702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264725 : Forces 13 101 13 [1,5,0,10,9,2,0,8,0,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step176837 : Forces 13 101 12 [1,5,0,10,9,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step264721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264723⟩, True.intro⟩, step264724⟩, step264725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109961 : Forces 13 101 11 [1,5,0,10,9,2,0,8,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176837
  decide +kernel

theorem step109962 : Forces 13 101 11 [1,5,0,0,9,2,10,8,0,0,3,4] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264726 : Forces 13 101 13 [1,5,0,0,9,2,0,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step264727 : Forces 13 101 13 [1,5,12,0,9,2,0,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step354703 : Forces 13 101 14 [1,5,0,12,9,2,0,8,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354704 : Forces 13 101 14 [1,5,13,12,9,2,0,8,10,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354705 : Forces 13 101 14 [1,5,0,12,9,2,13,8,10,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step354706 : Forces 13 101 14 [1,5,0,12,9,2,0,8,10,13,3,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step264728 : Forces 13 101 13 [1,5,0,12,9,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step354703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354705⟩, True.intro⟩, True.intro⟩, step354706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354707 : Forces 13 101 14 [1,5,0,0,9,2,12,8,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step354708 : Forces 13 101 14 [1,5,13,0,9,2,12,8,10,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354709 : Forces 13 101 14 [1,5,0,13,9,2,12,8,10,0,3,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step354710 : Forces 13 101 14 [1,5,0,0,9,2,12,8,10,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264729 : Forces 13 101 13 [1,5,0,0,9,2,12,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step354707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354708⟩, step354709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354711 : Forces 13 101 14 [1,5,0,0,9,2,0,8,10,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354712 : Forces 13 101 14 [1,5,13,0,9,2,0,8,10,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354713 : Forces 13 101 14 [1,5,0,13,9,2,0,8,10,12,3,4] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step354714 : Forces 13 101 14 [1,5,0,0,9,2,13,8,10,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step264730 : Forces 13 101 13 [1,5,0,0,9,2,0,8,10,12,3,4] [] Required := by
  refine splitGap ?_ step354711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354712⟩, step354713⟩, True.intro⟩, True.intro⟩, step354714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176838 : Forces 13 101 12 [1,5,0,0,9,2,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step264726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264727⟩, step264728⟩, True.intro⟩, True.intro⟩, step264729⟩, True.intro⟩, True.intro⟩, step264730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109963 : Forces 13 101 11 [1,5,0,0,9,2,0,8,10,0,3,4] [] Required := by
  refine advance 4 6 ?_ step176838
  decide +kernel

theorem step264731 : Forces 13 101 13 [1,5,0,0,9,2,0,8,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264732 : Forces 13 101 13 [1,5,12,0,9,2,0,8,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step406726 : Forces 13 101 15 [1,5,0,12,9,2,0,8,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433315 : Forces 13 101 16 [1,5,14,12,9,2,0,8,0,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433316 : Forces 13 101 16 [1,5,14,12,9,2,15,8,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step433317 : Forces 13 101 16 [1,5,14,12,9,2,0,8,15,10,3,4] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step406727 : Forces 13 101 15 [1,5,14,12,9,2,0,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step433315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433316⟩, True.intro⟩, step433317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406728 : Forces 13 101 15 [1,5,0,12,9,2,14,8,0,10,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step433318 : Forces 13 101 16 [1,5,0,12,9,2,0,8,14,10,3,4] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433319 : Forces 13 101 16 [1,5,15,12,9,2,0,8,14,10,3,4] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step433320 : Forces 13 101 16 [1,5,0,12,9,2,15,8,14,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step406729 : Forces 13 101 15 [1,5,0,12,9,2,0,8,14,10,3,4] [] Required := by
  refine splitGap ?_ step433318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354715 : Forces 13 101 14 [1,5,0,12,9,2,0,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step406726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406728⟩, True.intro⟩, step406729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264733 : Forces 13 101 13 [1,5,0,12,9,2,0,8,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step354715
  decide +kernel

theorem step264734 : Forces 13 101 13 [1,5,0,0,9,2,12,8,0,10,3,4] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step406730 : Forces 13 101 15 [1,5,0,0,9,2,0,8,12,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406731 : Forces 13 101 15 [1,5,14,0,9,2,0,8,12,10,3,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406732 : Forces 13 101 15 [1,5,0,14,9,2,0,8,12,10,3,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step406733 : Forces 13 101 15 [1,5,0,0,9,2,14,8,12,10,3,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step354716 : Forces 13 101 14 [1,5,0,0,9,2,0,8,12,10,3,4] [] Required := by
  refine splitGap ?_ step406730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406731⟩, step406732⟩, True.intro⟩, True.intro⟩, step406733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264735 : Forces 13 101 13 [1,5,0,0,9,2,0,8,12,10,3,4] [] Required := by
  refine advance 9 11 ?_ step354716
  decide +kernel

theorem step176839 : Forces 13 101 12 [1,5,0,0,9,2,0,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step264731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264732⟩, step264733⟩, True.intro⟩, True.intro⟩, step264734⟩, True.intro⟩, step264735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109964 : Forces 13 101 11 [1,5,0,0,9,2,0,8,0,10,3,4] [] Required := by
  refine advance 4 6 ?_ step176839
  decide +kernel

theorem step57707 : Forces 13 101 10 [1,5,0,0,9,2,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step109959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109960⟩, step109961⟩, True.intro⟩, True.intro⟩, step109962⟩, True.intro⟩, step109963⟩, step109964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109965 : Forces 13 101 11 [1,5,0,0,0,2,9,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step109966 : Forces 13 101 11 [1,5,10,0,0,2,9,8,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step264736 : Forces 13 101 13 [1,5,0,10,0,2,9,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step264737 : Forces 13 101 13 [1,5,12,10,0,2,9,8,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step264738 : Forces 13 101 13 [1,5,0,10,12,2,9,8,0,0,3,4] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(1250,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step354717 : Forces 13 101 14 [1,5,0,10,0,2,9,8,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354718 : Forces 13 101 14 [1,5,13,10,0,2,9,8,12,0,3,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step354719 : Forces 13 101 14 [1,5,0,10,13,2,9,8,12,0,3,4] [] Required := by
  refine priced 10005 [(444,p 0x19314918a40c51c628c44718838c2),(223,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step354720 : Forces 13 101 14 [1,5,0,10,0,2,9,8,12,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264739 : Forces 13 101 13 [1,5,0,10,0,2,9,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step354717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354718⟩, True.intro⟩, step354719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264740 : Forces 13 101 13 [1,5,0,10,0,2,9,8,0,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step176840 : Forces 13 101 12 [1,5,0,10,0,2,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step264736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264737⟩, True.intro⟩, step264738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264739⟩, step264740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109967 : Forces 13 101 11 [1,5,0,10,0,2,9,8,0,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176840
  decide +kernel

theorem step109968 : Forces 13 101 11 [1,5,0,0,10,2,9,8,0,0,3,4] [] Required := by
  refine priced 10006 [(139,p 0x1964c4a0624e312616929344718838c2),(139,p 0x1964c4a0624e2d2612929344718838c2),(139,p 0x1964c4a0624e2d261292933c618830c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264741 : Forces 13 101 13 [1,5,0,0,0,2,9,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step264742 : Forces 13 101 13 [1,5,12,0,0,2,9,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step354721 : Forces 13 101 14 [1,5,0,12,0,2,9,8,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354722 : Forces 13 101 14 [1,5,13,12,0,2,9,8,10,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step354723 : Forces 13 101 14 [1,5,0,12,13,2,9,8,10,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step354724 : Forces 13 101 14 [1,5,0,12,0,2,9,8,10,13,3,4] [] Required := by
  refine priced 73 [(3,p 0x2641483c618830c2),(1,p 0x1e314824318818c2),(10,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step264743 : Forces 13 101 13 [1,5,0,12,0,2,9,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step354721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354722⟩, True.intro⟩, step354723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264744 : Forces 13 101 13 [1,5,0,0,12,2,9,8,10,0,3,4] [] Required := by
  refine priced 9999 [(238,p 0x64c5246290314718a3133c718838c2),(714,p 0x19314914a40f24418820c2),(715,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step264745 : Forces 13 101 13 [1,5,0,0,0,2,9,8,10,12,3,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step176841 : Forces 13 101 12 [1,5,0,0,0,2,9,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step264741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264742⟩, step264743⟩, step264744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109969 : Forces 13 101 11 [1,5,0,0,0,2,9,8,10,0,3,4] [] Required := by
  refine advance 5 7 ?_ step176841
  decide +kernel

theorem step109970 : Forces 13 101 11 [1,5,0,0,0,2,9,8,0,10,3,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step57708 : Forces 13 101 10 [1,5,0,0,0,2,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step109965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109966⟩, step109967⟩, step109968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109969⟩, step109970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109971 : Forces 13 101 11 [1,5,0,0,0,2,0,8,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step176842 : Forces 13 101 12 [1,5,10,0,0,2,0,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step264746 : Forces 13 101 13 [1,5,10,11,0,2,0,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264747 : Forces 13 101 13 [1,5,10,11,12,2,0,8,9,0,3,4] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step354725 : Forces 13 101 14 [1,5,10,11,0,2,12,8,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step354726 : Forces 13 101 14 [1,5,10,11,13,2,12,8,9,0,3,4] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step354727 : Forces 13 101 14 [1,5,10,11,0,2,12,8,9,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step264748 : Forces 13 101 13 [1,5,10,11,0,2,12,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step354725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264749 : Forces 13 101 13 [1,5,10,11,0,2,0,8,9,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176843 : Forces 13 101 12 [1,5,10,11,0,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step264746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264747⟩, True.intro⟩, step264748⟩, True.intro⟩, True.intro⟩, step264749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264750 : Forces 13 101 13 [1,5,10,0,11,2,0,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264751 : Forces 13 101 13 [1,5,10,12,11,2,0,8,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c8)] ?_
  decide +kernel

theorem step264752 : Forces 13 101 13 [1,5,10,0,11,2,12,8,9,0,3,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step264753 : Forces 13 101 13 [1,5,10,0,11,2,0,8,9,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step176844 : Forces 13 101 12 [1,5,10,0,11,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step264750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264751⟩, True.intro⟩, True.intro⟩, step264752⟩, True.intro⟩, True.intro⟩, step264753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264754 : Forces 13 101 13 [1,5,10,0,0,2,11,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step264755 : Forces 13 101 13 [1,5,10,12,0,2,11,8,9,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step264756 : Forces 13 101 13 [1,5,10,0,12,2,11,8,9,0,3,4] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c52078c41862083102),(2353,p 0xb5282108)] ?_
  decide +kernel

theorem step264757 : Forces 13 101 13 [1,5,10,0,0,2,11,8,9,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176845 : Forces 13 101 12 [1,5,10,0,0,2,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step264754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264755⟩, step264756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176846 : Forces 13 101 12 [1,5,10,0,0,2,0,8,9,11,3,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step109972 : Forces 13 101 11 [1,5,10,0,0,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step176842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176843⟩, step176844⟩, True.intro⟩, step176845⟩, True.intro⟩, True.intro⟩, step176846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176847 : Forces 13 101 12 [1,5,0,10,0,2,0,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176848 : Forces 13 101 12 [1,5,11,10,0,2,0,8,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step264758 : Forces 13 101 13 [1,5,0,10,11,2,0,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step264759 : Forces 13 101 13 [1,5,12,10,11,2,0,8,9,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264760 : Forces 13 101 13 [1,5,0,10,11,2,12,8,9,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step264761 : Forces 13 101 13 [1,5,0,10,11,2,0,8,9,12,3,4] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step176849 : Forces 13 101 12 [1,5,0,10,11,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step264758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264760⟩, True.intro⟩, True.intro⟩, step264761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264762 : Forces 13 101 13 [1,5,0,10,0,2,11,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step264763 : Forces 13 101 13 [1,5,12,10,0,2,11,8,9,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step264764 : Forces 13 101 13 [1,5,0,10,12,2,11,8,9,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step264765 : Forces 13 101 13 [1,5,0,10,0,2,11,8,9,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176850 : Forces 13 101 12 [1,5,0,10,0,2,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step264762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264763⟩, True.intro⟩, step264764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176851 : Forces 13 101 12 [1,5,0,10,0,2,0,8,9,11,3,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step109973 : Forces 13 101 11 [1,5,0,10,0,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step176847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176848⟩, True.intro⟩, step176849⟩, True.intro⟩, step176850⟩, True.intro⟩, True.intro⟩, step176851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176852 : Forces 13 101 12 [1,5,0,0,10,2,0,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step176853 : Forces 13 101 12 [1,5,11,0,10,2,0,8,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step354728 : Forces 13 101 14 [1,5,0,11,10,2,0,8,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step354729 : Forces 13 101 14 [1,5,13,11,10,2,0,8,9,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354730 : Forces 13 101 14 [1,5,0,11,10,2,13,8,9,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step406734 : Forces 13 101 15 [1,5,0,11,10,2,0,8,9,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406735 : Forces 13 101 15 [1,5,14,11,10,2,0,8,9,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step406736 : Forces 13 101 15 [1,5,0,11,10,2,14,8,9,13,3,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step354731 : Forces 13 101 14 [1,5,0,11,10,2,0,8,9,13,3,4] [] Required := by
  refine splitGap ?_ step406734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264766 : Forces 13 101 13 [1,5,0,11,10,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step354728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354730⟩, True.intro⟩, True.intro⟩, step354731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176854 : Forces 13 101 12 [1,5,0,11,10,2,0,8,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264766
  decide +kernel

theorem step406737 : Forces 13 101 15 [1,5,0,0,10,2,11,8,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406738 : Forces 13 101 15 [1,5,14,0,10,2,11,8,9,0,3,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step433321 : Forces 13 101 16 [1,5,0,14,10,2,11,8,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433322 : Forces 13 101 16 [1,5,15,14,10,2,11,8,9,0,3,4] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step433323 : Forces 13 101 16 [1,5,0,14,10,2,11,8,9,15,3,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step406739 : Forces 13 101 15 [1,5,0,14,10,2,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step433321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406740 : Forces 13 101 15 [1,5,0,0,10,2,11,8,9,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step354732 : Forces 13 101 14 [1,5,0,0,10,2,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step406737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406738⟩, step406739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264767 : Forces 13 101 13 [1,5,0,0,10,2,11,8,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step354732
  decide +kernel

theorem step176855 : Forces 13 101 12 [1,5,0,0,10,2,11,8,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264767
  decide +kernel

theorem step354733 : Forces 13 101 14 [1,5,0,0,10,2,0,8,9,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354734 : Forces 13 101 14 [1,5,13,0,10,2,0,8,9,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354735 : Forces 13 101 14 [1,5,0,13,10,2,0,8,9,11,3,4] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step354736 : Forces 13 101 14 [1,5,0,0,10,2,13,8,9,11,3,4] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step264768 : Forces 13 101 13 [1,5,0,0,10,2,0,8,9,11,3,4] [] Required := by
  refine splitGap ?_ step354733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354734⟩, step354735⟩, True.intro⟩, True.intro⟩, step354736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176856 : Forces 13 101 12 [1,5,0,0,10,2,0,8,9,11,3,4] [] Required := by
  refine advance 4 6 ?_ step264768
  decide +kernel

theorem step109974 : Forces 13 101 11 [1,5,0,0,10,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step176852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176853⟩, step176854⟩, True.intro⟩, True.intro⟩, step176855⟩, True.intro⟩, True.intro⟩, step176856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176857 : Forces 13 101 12 [1,5,0,0,0,2,10,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step176858 : Forces 13 101 12 [1,5,11,0,0,2,10,8,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step354737 : Forces 13 101 14 [1,5,0,11,0,2,10,8,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step354738 : Forces 13 101 14 [1,5,13,11,0,2,10,8,9,0,3,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step354739 : Forces 13 101 14 [1,5,0,11,13,2,10,8,9,0,3,4] [] Required := by
  refine priced 10005 [(444,p 0x19314918a40c51c628c44718838c2),(223,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step354740 : Forces 13 101 14 [1,5,0,11,0,2,10,8,9,13,3,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step264769 : Forces 13 101 13 [1,5,0,11,0,2,10,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step354737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354738⟩, True.intro⟩, step354739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176859 : Forces 13 101 12 [1,5,0,11,0,2,10,8,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264769
  decide +kernel

theorem step406741 : Forces 13 101 15 [1,5,0,0,11,2,10,8,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406742 : Forces 13 101 15 [1,5,14,0,11,2,10,8,9,0,3,4] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step406743 : Forces 13 101 15 [1,5,0,14,11,2,10,8,9,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step406744 : Forces 13 101 15 [1,5,0,0,11,2,10,8,9,14,3,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step354741 : Forces 13 101 14 [1,5,0,0,11,2,10,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step406741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406742⟩, step406743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264770 : Forces 13 101 13 [1,5,0,0,11,2,10,8,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step354741
  decide +kernel

theorem step176860 : Forces 13 101 12 [1,5,0,0,11,2,10,8,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264770
  decide +kernel

theorem step176861 : Forces 13 101 12 [1,5,0,0,0,2,10,8,9,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step109975 : Forces 13 101 11 [1,5,0,0,0,2,10,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step176857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176858⟩, step176859⟩, step176860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109976 : Forces 13 101 11 [1,5,0,0,0,2,0,8,9,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step57709 : Forces 13 101 10 [1,5,0,0,0,2,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step109971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109972⟩, step109973⟩, step109974⟩, True.intro⟩, step109975⟩, True.intro⟩, True.intro⟩, step109976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109977 : Forces 13 101 11 [1,5,0,0,0,2,0,8,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109978 : Forces 13 101 11 [1,5,10,0,0,2,0,8,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step176862 : Forces 13 101 12 [1,5,0,10,0,2,0,8,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176863 : Forces 13 101 12 [1,5,11,10,0,2,0,8,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step406745 : Forces 13 101 15 [1,5,0,10,11,2,0,8,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433324 : Forces 13 101 16 [1,5,14,10,11,2,0,8,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433325 : Forces 13 101 16 [1,5,14,10,11,2,15,8,0,9,3,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step433326 : Forces 13 101 16 [1,5,14,10,11,2,0,8,15,9,3,4] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step406746 : Forces 13 101 15 [1,5,14,10,11,2,0,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step433324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433325⟩, True.intro⟩, step433326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406747 : Forces 13 101 15 [1,5,0,10,11,2,14,8,0,9,3,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step406748 : Forces 13 101 15 [1,5,0,10,11,2,0,8,14,9,3,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step354742 : Forces 13 101 14 [1,5,0,10,11,2,0,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step406745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406747⟩, True.intro⟩, step406748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264771 : Forces 13 101 13 [1,5,0,10,11,2,0,8,0,9,3,4] [] Required := by
  refine advance 4 6 ?_ step354742
  decide +kernel

theorem step176864 : Forces 13 101 12 [1,5,0,10,11,2,0,8,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step264771
  decide +kernel

theorem step406749 : Forces 13 101 15 [1,5,0,10,0,2,11,8,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406750 : Forces 13 101 15 [1,5,14,10,0,2,11,8,0,9,3,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step406751 : Forces 13 101 15 [1,5,0,10,14,2,11,8,0,9,3,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433327 : Forces 13 101 16 [1,5,0,10,0,2,11,8,14,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433328 : Forces 13 101 16 [1,5,15,10,0,2,11,8,14,9,3,4] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step433329 : Forces 13 101 16 [1,5,0,10,15,2,11,8,14,9,3,4] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step406752 : Forces 13 101 15 [1,5,0,10,0,2,11,8,14,9,3,4] [] Required := by
  refine splitGap ?_ step433327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433328⟩, True.intro⟩, step433329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354743 : Forces 13 101 14 [1,5,0,10,0,2,11,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step406749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406750⟩, True.intro⟩, step406751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264772 : Forces 13 101 13 [1,5,0,10,0,2,11,8,0,9,3,4] [] Required := by
  refine advance 5 7 ?_ step354743
  decide +kernel

theorem step176865 : Forces 13 101 12 [1,5,0,10,0,2,11,8,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step264772
  decide +kernel

theorem step176866 : Forces 13 101 12 [1,5,0,10,0,2,0,8,11,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step109979 : Forces 13 101 11 [1,5,0,10,0,2,0,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step176862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176863⟩, True.intro⟩, step176864⟩, True.intro⟩, step176865⟩, True.intro⟩, step176866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109980 : Forces 13 101 11 [1,5,0,0,10,2,0,8,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109981 : Forces 13 101 11 [1,5,0,0,0,2,10,8,0,9,3,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step109982 : Forces 13 101 11 [1,5,0,0,0,2,0,8,10,9,3,4] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step57710 : Forces 13 101 10 [1,5,0,0,0,2,0,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step109977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109978⟩, step109979⟩, step109980⟩, True.intro⟩, step109981⟩, True.intro⟩, step109982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57711 : Forces 13 101 10 [1,5,0,0,0,2,0,0,8,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109983 : Forces 13 101 11 [1,5,9,0,0,2,0,0,8,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step176867 : Forces 13 101 12 [1,5,9,10,0,2,0,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step176868 : Forces 13 101 12 [1,5,9,10,11,2,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step264773 : Forces 13 101 13 [1,5,9,10,0,2,11,0,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step264774 : Forces 13 101 13 [1,5,9,10,12,2,11,0,8,0,3,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step264775 : Forces 13 101 13 [1,5,9,10,0,2,11,12,8,0,3,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step264776 : Forces 13 101 13 [1,5,9,10,0,2,11,0,8,12,3,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step176869 : Forces 13 101 12 [1,5,9,10,0,2,11,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step264773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264774⟩, True.intro⟩, True.intro⟩, step264775⟩, True.intro⟩, step264776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176870 : Forces 13 101 12 [1,5,9,10,0,2,0,11,8,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176871 : Forces 13 101 12 [1,5,9,10,0,2,0,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109984 : Forces 13 101 11 [1,5,9,10,0,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step176867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176868⟩, True.intro⟩, step176869⟩, step176870⟩, True.intro⟩, step176871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176872 : Forces 13 101 12 [1,5,9,0,10,2,0,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176873 : Forces 13 101 12 [1,5,9,11,10,2,0,0,8,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step176874 : Forces 13 101 12 [1,5,9,0,10,2,11,0,8,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c524992838841868841842082102),(1,p 0x16a5084202108),(1,p 0x84202108),(1,p 0x4210)] ?_
  decide +kernel

theorem step354744 : Forces 13 101 14 [1,5,9,0,10,2,0,11,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354745 : Forces 13 101 14 [1,5,9,13,10,2,0,11,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step354746 : Forces 13 101 14 [1,5,9,0,10,2,13,11,8,0,3,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step354747 : Forces 13 101 14 [1,5,9,0,10,2,0,11,8,13,3,4] [] Required := by
  refine priced 10005 [(541,p 0x992730839478c41862083102),(270,p 0x2241cc1ce51a2106),(1892,p 0x3c73982108)] ?_
  decide +kernel

theorem step264777 : Forces 13 101 13 [1,5,9,0,10,2,0,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step354744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354745⟩, True.intro⟩, True.intro⟩, step354746⟩, True.intro⟩, True.intro⟩, step354747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176875 : Forces 13 101 12 [1,5,9,0,10,2,0,11,8,0,3,4] [] Required := by
  refine advance 4 6 ?_ step264777
  decide +kernel

theorem step176876 : Forces 13 101 12 [1,5,9,0,10,2,0,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109985 : Forces 13 101 11 [1,5,9,0,10,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step176872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176873⟩, True.intro⟩, True.intro⟩, step176874⟩, step176875⟩, True.intro⟩, step176876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176877 : Forces 13 101 12 [1,5,9,0,0,2,10,0,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step354748 : Forces 13 101 14 [1,5,9,11,0,2,10,0,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step354749 : Forces 13 101 14 [1,5,9,11,13,2,10,0,8,0,3,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step354750 : Forces 13 101 14 [1,5,9,11,0,2,10,13,8,0,3,4] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step354751 : Forces 13 101 14 [1,5,9,11,0,2,10,0,8,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step264778 : Forces 13 101 13 [1,5,9,11,0,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step354748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354749⟩, True.intro⟩, True.intro⟩, step354750⟩, True.intro⟩, step354751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176878 : Forces 13 101 12 [1,5,9,11,0,2,10,0,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264778
  decide +kernel

theorem step176879 : Forces 13 101 12 [1,5,9,0,11,2,10,0,8,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c524992838841868841842082102),(1,p 0x16a5084202108),(1,p 0x84202108),(1,p 0x4210)] ?_
  decide +kernel

theorem step354752 : Forces 13 101 14 [1,5,9,0,0,2,10,11,8,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step354753 : Forces 13 101 14 [1,5,9,13,0,2,10,11,8,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e3148),(833,p 0x314a)] ?_
  decide +kernel

theorem step354754 : Forces 13 101 14 [1,5,9,0,13,2,10,11,8,0,3,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step354755 : Forces 13 101 14 [1,5,9,0,0,2,10,11,8,13,3,4] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step264779 : Forces 13 101 13 [1,5,9,0,0,2,10,11,8,0,3,4] [] Required := by
  refine splitGap ?_ step354752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354753⟩, step354754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176880 : Forces 13 101 12 [1,5,9,0,0,2,10,11,8,0,3,4] [] Required := by
  refine advance 5 7 ?_ step264779
  decide +kernel

theorem step176881 : Forces 13 101 12 [1,5,9,0,0,2,10,0,8,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109986 : Forces 13 101 11 [1,5,9,0,0,2,10,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step176877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176878⟩, step176879⟩, True.intro⟩, True.intro⟩, step176880⟩, True.intro⟩, step176881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176882 : Forces 13 101 12 [1,5,9,0,0,2,0,10,8,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step264780 : Forces 13 101 13 [1,5,9,11,0,2,0,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264781 : Forces 13 101 13 [1,5,9,11,12,2,0,10,8,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264782 : Forces 13 101 13 [1,5,9,11,0,2,12,10,8,0,3,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step264783 : Forces 13 101 13 [1,5,9,11,0,2,0,10,8,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step176883 : Forces 13 101 12 [1,5,9,11,0,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264781⟩, True.intro⟩, step264782⟩, True.intro⟩, True.intro⟩, step264783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264784 : Forces 13 101 13 [1,5,9,0,11,2,0,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step264785 : Forces 13 101 13 [1,5,9,12,11,2,0,10,8,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c8)] ?_
  decide +kernel

theorem step264786 : Forces 13 101 13 [1,5,9,0,11,2,12,10,8,0,3,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step264787 : Forces 13 101 13 [1,5,9,0,11,2,0,10,8,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step176884 : Forces 13 101 12 [1,5,9,0,11,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264785⟩, True.intro⟩, True.intro⟩, step264786⟩, True.intro⟩, True.intro⟩, step264787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264788 : Forces 13 101 13 [1,5,9,0,0,2,11,10,8,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step264789 : Forces 13 101 13 [1,5,9,12,0,2,11,10,8,0,3,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step264790 : Forces 13 101 13 [1,5,9,0,12,2,11,10,8,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step264791 : Forces 13 101 13 [1,5,9,0,0,2,11,10,8,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step176885 : Forces 13 101 12 [1,5,9,0,0,2,11,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step264788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264789⟩, step264790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176886 : Forces 13 101 12 [1,5,9,0,0,2,0,10,8,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step109987 : Forces 13 101 11 [1,5,9,0,0,2,0,10,8,0,3,4] [] Required := by
  refine splitGap ?_ step176882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176883⟩, step176884⟩, True.intro⟩, step176885⟩, True.intro⟩, True.intro⟩, step176886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109988 : Forces 13 101 11 [1,5,9,0,0,2,0,0,8,10,3,4] [] Required := by
  refine priced 10000 [(385,p 0x55320e61e68841842082102),(384,p 0x4d320e61e68841842082102),(385,p 0x4d11ce61a68841842082102),(1154,p 0x4d11ce61a2908),(384,p 0x4cf1ce61a2908)] ?_
  decide +kernel

theorem step57712 : Forces 13 101 10 [1,5,9,0,0,2,0,0,8,0,3,4] [] Required := by
  refine splitGap ?_ step109983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109984⟩, step109985⟩, True.intro⟩, step109986⟩, step109987⟩, True.intro⟩, step109988⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
