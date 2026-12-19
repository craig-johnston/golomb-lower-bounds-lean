import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47140 : Forces 13 101 9 [3,1,0,0,0,0,6,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47141 : Forces 13 101 9 [3,1,8,0,0,0,6,7,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc98b5094a46962108)] ?_
  decide +kernel

theorem step96729 : Forces 13 101 10 [3,1,0,8,0,0,6,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96730 : Forces 13 101 10 [3,1,9,8,0,0,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step161685 : Forces 13 101 11 [3,1,0,8,9,0,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161686 : Forces 13 101 11 [3,1,10,8,9,0,6,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step161687 : Forces 13 101 11 [3,1,0,8,9,10,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step161688 : Forces 13 101 11 [3,1,0,8,9,0,6,7,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step161689 : Forces 13 101 11 [3,1,0,8,9,0,6,7,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96731 : Forces 13 101 10 [3,1,0,8,9,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161686⟩, True.intro⟩, True.intro⟩, step161687⟩, True.intro⟩, True.intro⟩, step161688⟩, True.intro⟩, step161689⟩, True.intro⟩
  decide +kernel

theorem step161690 : Forces 13 101 11 [3,1,0,8,0,9,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161691 : Forces 13 101 11 [3,1,10,8,0,9,6,7,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step246707 : Forces 13 101 12 [3,1,0,8,10,9,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step246708 : Forces 13 101 12 [3,1,11,8,10,9,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step246709 : Forces 13 101 12 [3,1,0,8,10,9,6,7,11,5,0,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step246710 : Forces 13 101 12 [3,1,0,8,10,9,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step161692 : Forces 13 101 11 [3,1,0,8,10,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step246707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246709⟩, True.intro⟩, step246710⟩, True.intro⟩
  decide +kernel

theorem step161693 : Forces 13 101 11 [3,1,0,8,0,9,6,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161694 : Forces 13 101 11 [3,1,0,8,0,9,6,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96732 : Forces 13 101 10 [3,1,0,8,0,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161691⟩, True.intro⟩, step161692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161693⟩, True.intro⟩, step161694⟩, True.intro⟩
  decide +kernel

theorem step96733 : Forces 13 101 10 [3,1,0,8,0,0,6,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step161695 : Forces 13 101 11 [3,1,0,8,0,0,6,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step161696 : Forces 13 101 11 [3,1,10,8,0,0,6,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342852 : Forces 13 101 13 [3,1,0,8,10,0,6,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342853 : Forces 13 101 13 [3,1,12,8,10,0,6,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342854 : Forces 13 101 13 [3,1,0,8,10,12,6,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342855 : Forces 13 101 13 [3,1,0,8,10,0,6,7,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step246711 : Forces 13 101 12 [3,1,0,8,10,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step342852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342853⟩, True.intro⟩, True.intro⟩, step342854⟩, True.intro⟩, True.intro⟩, step342855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161697 : Forces 13 101 11 [3,1,0,8,10,0,6,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246711
  decide +kernel

theorem step161698 : Forces 13 101 11 [3,1,0,8,0,10,6,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161699 : Forces 13 101 11 [3,1,0,8,0,0,6,7,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step96734 : Forces 13 101 10 [3,1,0,8,0,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step161695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161696⟩, True.intro⟩, step161697⟩, step161698⟩, True.intro⟩, True.intro⟩, step161699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47142 : Forces 13 101 9 [3,1,0,8,0,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96730⟩, True.intro⟩, step96731⟩, step96732⟩, True.intro⟩, True.intro⟩, step96733⟩, True.intro⟩, step96734⟩, True.intro⟩
  decide +kernel

theorem step96735 : Forces 13 101 10 [3,1,0,0,8,0,6,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96736 : Forces 13 101 10 [3,1,9,0,8,0,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step161700 : Forces 13 101 11 [3,1,0,9,8,0,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161701 : Forces 13 101 11 [3,1,10,9,8,0,6,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step161702 : Forces 13 101 11 [3,1,0,9,8,10,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step161703 : Forces 13 101 11 [3,1,0,9,8,0,6,7,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step161704 : Forces 13 101 11 [3,1,0,9,8,0,6,7,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step96737 : Forces 13 101 10 [3,1,0,9,8,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161701⟩, True.intro⟩, True.intro⟩, step161702⟩, True.intro⟩, True.intro⟩, step161703⟩, True.intro⟩, step161704⟩, True.intro⟩
  decide +kernel

theorem step161705 : Forces 13 101 11 [3,1,0,0,8,9,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step161706 : Forces 13 101 11 [3,1,10,0,8,9,6,7,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41852082102),(1,p 0x3262d454a4a04a4e2c420c2104),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step246712 : Forces 13 101 12 [3,1,0,10,8,9,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step246713 : Forces 13 101 12 [3,1,11,10,8,9,6,7,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step246714 : Forces 13 101 12 [3,1,0,10,8,9,6,7,11,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step246715 : Forces 13 101 12 [3,1,0,10,8,9,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step161707 : Forces 13 101 11 [3,1,0,10,8,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step246712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246714⟩, True.intro⟩, step246715⟩, True.intro⟩
  decide +kernel

theorem step161708 : Forces 13 101 11 [3,1,0,0,8,9,6,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step161709 : Forces 13 101 11 [3,1,0,0,8,9,6,7,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step96738 : Forces 13 101 10 [3,1,0,0,8,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161706⟩, step161707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161708⟩, True.intro⟩, step161709⟩, True.intro⟩
  decide +kernel

theorem step96739 : Forces 13 101 10 [3,1,0,0,8,0,6,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step161710 : Forces 13 101 11 [3,1,0,0,8,0,6,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step161711 : Forces 13 101 11 [3,1,10,0,8,0,6,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342856 : Forces 13 101 13 [3,1,0,10,8,0,6,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342857 : Forces 13 101 13 [3,1,12,10,8,0,6,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342858 : Forces 13 101 13 [3,1,0,10,8,12,6,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342859 : Forces 13 101 13 [3,1,0,10,8,0,6,7,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step246716 : Forces 13 101 12 [3,1,0,10,8,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step342856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342857⟩, True.intro⟩, True.intro⟩, step342858⟩, True.intro⟩, True.intro⟩, step342859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161712 : Forces 13 101 11 [3,1,0,10,8,0,6,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246716
  decide +kernel

theorem step161713 : Forces 13 101 11 [3,1,0,0,8,10,6,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step161714 : Forces 13 101 11 [3,1,0,0,8,0,6,7,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step96740 : Forces 13 101 10 [3,1,0,0,8,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step161710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161711⟩, step161712⟩, True.intro⟩, step161713⟩, True.intro⟩, True.intro⟩, step161714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47143 : Forces 13 101 9 [3,1,0,0,8,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96736⟩, step96737⟩, True.intro⟩, step96738⟩, True.intro⟩, True.intro⟩, step96739⟩, True.intro⟩, step96740⟩, True.intro⟩
  decide +kernel

theorem step96741 : Forces 13 101 10 [3,1,0,0,0,8,6,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96742 : Forces 13 101 10 [3,1,9,0,0,8,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step161715 : Forces 13 101 11 [3,1,0,9,0,8,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161716 : Forces 13 101 11 [3,1,10,9,0,8,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step246717 : Forces 13 101 12 [3,1,0,9,10,8,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step246718 : Forces 13 101 12 [3,1,11,9,10,8,6,7,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step246719 : Forces 13 101 12 [3,1,0,9,10,8,6,7,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step246720 : Forces 13 101 12 [3,1,0,9,10,8,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step161717 : Forces 13 101 11 [3,1,0,9,10,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step246717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246719⟩, True.intro⟩, step246720⟩, True.intro⟩
  decide +kernel

theorem step161718 : Forces 13 101 11 [3,1,0,9,0,8,6,7,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step246721 : Forces 13 101 12 [3,1,0,9,0,8,6,7,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step246722 : Forces 13 101 12 [3,1,11,9,0,8,6,7,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step449075 : Forces 13 101 17 [3,1,0,9,11,8,6,7,0,5,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449076 : Forces 13 101 17 [3,1,16,9,11,8,6,7,0,5,10,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step449077 : Forces 13 101 17 [3,1,0,9,11,8,6,7,16,5,10,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step443945 : Forces 13 101 16 [3,1,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step449075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430922 : Forces 13 101 15 [3,1,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 9 11 ?_ step443945
  decide +kernel

theorem step400868 : Forces 13 101 14 [3,1,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 5 7 ?_ step430922
  decide +kernel

theorem step342860 : Forces 13 101 13 [3,1,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 6 8 ?_ step400868
  decide +kernel

theorem step246723 : Forces 13 101 12 [3,1,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step342860
  decide +kernel

theorem step246724 : Forces 13 101 12 [3,1,0,9,0,8,6,7,11,5,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step161719 : Forces 13 101 11 [3,1,0,9,0,8,6,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step246721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246722⟩, True.intro⟩, step246723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96743 : Forces 13 101 10 [3,1,0,9,0,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step161715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161716⟩, True.intro⟩, step161717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161718⟩, True.intro⟩, step161719⟩, True.intro⟩
  decide +kernel

theorem step96744 : Forces 13 101 10 [3,1,0,0,9,8,6,7,0,5,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step96745 : Forces 13 101 10 [3,1,0,0,0,8,6,7,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step96746 : Forces 13 101 10 [3,1,0,0,0,8,6,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step47144 : Forces 13 101 9 [3,1,0,0,0,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step96741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96742⟩, step96743⟩, step96744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96745⟩, True.intro⟩, step96746⟩, True.intro⟩
  decide +kernel

theorem step47145 : Forces 13 101 9 [3,1,0,0,0,0,6,7,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step47146 : Forces 13 101 9 [3,1,0,0,0,0,6,7,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step20536 : Forces 13 101 8 [3,1,0,0,0,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step47140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47141⟩, step47142⟩, step47143⟩, step47144⟩, True.intro⟩, True.intro⟩, step47145⟩, True.intro⟩, step47146⟩, True.intro⟩
  decide +kernel

theorem step20537 : Forces 13 101 8 [3,1,0,0,0,0,6,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4a9283913cd24418820c2)] ?_
  decide +kernel

theorem step47147 : Forces 13 101 9 [3,1,0,0,0,0,6,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47148 : Forces 13 101 9 [3,1,8,0,0,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161720 : Forces 13 101 11 [3,1,0,8,0,0,6,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161721 : Forces 13 101 11 [3,1,10,8,0,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246725 : Forces 13 101 12 [3,1,0,8,10,0,6,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246726 : Forces 13 101 12 [3,1,11,8,10,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400869 : Forces 13 101 14 [3,1,0,8,10,11,6,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step400870 : Forces 13 101 14 [3,1,13,8,10,11,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443946 : Forces 13 101 16 [3,1,0,8,10,11,6,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443947 : Forces 13 101 16 [3,1,15,8,10,11,6,13,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step443948 : Forces 13 101 16 [3,1,0,8,10,11,6,13,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step430923 : Forces 13 101 15 [3,1,0,8,10,11,6,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step443946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400871 : Forces 13 101 14 [3,1,0,8,10,11,6,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430923
  decide +kernel

theorem step400872 : Forces 13 101 14 [3,1,0,8,10,11,6,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step342861 : Forces 13 101 13 [3,1,0,8,10,11,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step400869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400871⟩, step400872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246727 : Forces 13 101 12 [3,1,0,8,10,11,6,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342861
  decide +kernel

theorem step400873 : Forces 13 101 14 [3,1,0,8,10,0,6,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400874 : Forces 13 101 14 [3,1,13,8,10,0,6,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443949 : Forces 13 101 16 [3,1,0,8,10,13,6,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443950 : Forces 13 101 16 [3,1,15,8,10,13,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step443951 : Forces 13 101 16 [3,1,0,8,10,13,6,11,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step430924 : Forces 13 101 15 [3,1,0,8,10,13,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step443949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400875 : Forces 13 101 14 [3,1,0,8,10,13,6,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430924
  decide +kernel

theorem step400876 : Forces 13 101 14 [3,1,0,8,10,0,6,11,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step342862 : Forces 13 101 13 [3,1,0,8,10,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400874⟩, True.intro⟩, True.intro⟩, step400875⟩, True.intro⟩, True.intro⟩, step400876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246728 : Forces 13 101 12 [3,1,0,8,10,0,6,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342862
  decide +kernel

theorem step400877 : Forces 13 101 14 [3,1,0,8,10,0,6,0,11,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step400878 : Forces 13 101 14 [3,1,13,8,10,0,6,0,11,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400879 : Forces 13 101 14 [3,1,0,8,10,13,6,0,11,5,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step400880 : Forces 13 101 14 [3,1,0,8,10,0,6,13,11,5,7,2] [] Required := by
  refine priced 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step342863 : Forces 13 101 13 [3,1,0,8,10,0,6,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step400877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400878⟩, True.intro⟩, True.intro⟩, step400879⟩, True.intro⟩, step400880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246729 : Forces 13 101 12 [3,1,0,8,10,0,6,0,11,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342863
  decide +kernel

theorem step161722 : Forces 13 101 11 [3,1,0,8,10,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246726⟩, True.intro⟩, True.intro⟩, step246727⟩, True.intro⟩, step246728⟩, step246729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246730 : Forces 13 101 12 [3,1,0,8,0,10,6,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step246731 : Forces 13 101 12 [3,1,11,8,0,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400881 : Forces 13 101 14 [3,1,0,8,11,10,6,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step400882 : Forces 13 101 14 [3,1,13,8,11,10,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400883 : Forces 13 101 14 [3,1,0,8,11,10,6,13,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step400884 : Forces 13 101 14 [3,1,0,8,11,10,6,0,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step342864 : Forces 13 101 13 [3,1,0,8,11,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step400881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400883⟩, step400884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246732 : Forces 13 101 12 [3,1,0,8,11,10,6,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342864
  decide +kernel

theorem step400885 : Forces 13 101 14 [3,1,0,8,0,10,6,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400886 : Forces 13 101 14 [3,1,13,8,0,10,6,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443952 : Forces 13 101 16 [3,1,0,8,13,10,6,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443953 : Forces 13 101 16 [3,1,15,8,13,10,6,11,0,5,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step443954 : Forces 13 101 16 [3,1,0,8,13,10,6,11,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step430925 : Forces 13 101 15 [3,1,0,8,13,10,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step443952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400887 : Forces 13 101 14 [3,1,0,8,13,10,6,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430925
  decide +kernel

theorem step400888 : Forces 13 101 14 [3,1,0,8,0,10,6,11,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342865 : Forces 13 101 13 [3,1,0,8,0,10,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400886⟩, True.intro⟩, step400887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246733 : Forces 13 101 12 [3,1,0,8,0,10,6,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342865
  decide +kernel

theorem step246734 : Forces 13 101 12 [3,1,0,8,0,10,6,0,11,5,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161723 : Forces 13 101 11 [3,1,0,8,0,10,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246731⟩, True.intro⟩, step246732⟩, True.intro⟩, True.intro⟩, step246733⟩, step246734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246735 : Forces 13 101 12 [3,1,0,8,0,0,6,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step246736 : Forces 13 101 12 [3,1,11,8,0,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400889 : Forces 13 101 14 [3,1,0,8,11,0,6,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400890 : Forces 13 101 14 [3,1,13,8,11,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400891 : Forces 13 101 14 [3,1,0,8,11,13,6,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step400892 : Forces 13 101 14 [3,1,0,8,11,0,6,10,13,5,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step342866 : Forces 13 101 13 [3,1,0,8,11,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400890⟩, True.intro⟩, True.intro⟩, step400891⟩, True.intro⟩, True.intro⟩, step400892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246737 : Forces 13 101 12 [3,1,0,8,11,0,6,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342866
  decide +kernel

theorem step400893 : Forces 13 101 14 [3,1,0,8,0,11,6,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400894 : Forces 13 101 14 [3,1,13,8,0,11,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443955 : Forces 13 101 16 [3,1,0,8,13,11,6,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443956 : Forces 13 101 16 [3,1,15,8,13,11,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step443957 : Forces 13 101 16 [3,1,0,8,13,11,6,10,15,5,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step430926 : Forces 13 101 15 [3,1,0,8,13,11,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step443955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400895 : Forces 13 101 14 [3,1,0,8,13,11,6,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430926
  decide +kernel

theorem step400896 : Forces 13 101 14 [3,1,0,8,0,11,6,10,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step342867 : Forces 13 101 13 [3,1,0,8,0,11,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400894⟩, True.intro⟩, step400895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246738 : Forces 13 101 12 [3,1,0,8,0,11,6,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342867
  decide +kernel

theorem step246739 : Forces 13 101 12 [3,1,0,8,0,0,6,10,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161724 : Forces 13 101 11 [3,1,0,8,0,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step246735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246736⟩, True.intro⟩, step246737⟩, step246738⟩, True.intro⟩, True.intro⟩, step246739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161725 : Forces 13 101 11 [3,1,0,8,0,0,6,0,10,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x54941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x84206962948)] ?_
  decide +kernel

theorem step96747 : Forces 13 101 10 [3,1,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step161720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161721⟩, True.intro⟩, step161722⟩, step161723⟩, True.intro⟩, step161724⟩, step161725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47149 : Forces 13 101 9 [3,1,0,8,0,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96747
  decide +kernel

theorem step161726 : Forces 13 101 11 [3,1,0,0,8,0,6,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step161727 : Forces 13 101 11 [3,1,10,0,8,0,6,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step246740 : Forces 13 101 12 [3,1,0,10,8,0,6,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246741 : Forces 13 101 12 [3,1,11,10,8,0,6,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step246742 : Forces 13 101 12 [3,1,0,10,8,11,6,0,0,5,7,2] [] Required := by
  refine priced 2 [(1,p 0x55121070e18c4)] ?_
  decide +kernel

theorem step400897 : Forces 13 101 14 [3,1,0,10,8,0,6,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400898 : Forces 13 101 14 [3,1,13,10,8,0,6,11,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443958 : Forces 13 101 16 [3,1,0,10,8,13,6,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443959 : Forces 13 101 16 [3,1,15,10,8,13,6,11,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step443960 : Forces 13 101 16 [3,1,0,10,8,13,6,11,15,5,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step430927 : Forces 13 101 15 [3,1,0,10,8,13,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step443958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400899 : Forces 13 101 14 [3,1,0,10,8,13,6,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430927
  decide +kernel

theorem step400900 : Forces 13 101 14 [3,1,0,10,8,0,6,11,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step342868 : Forces 13 101 13 [3,1,0,10,8,0,6,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step400897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400898⟩, True.intro⟩, True.intro⟩, step400899⟩, True.intro⟩, True.intro⟩, step400900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246743 : Forces 13 101 12 [3,1,0,10,8,0,6,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342868
  decide +kernel

theorem step400901 : Forces 13 101 14 [3,1,0,10,8,0,6,0,11,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step400902 : Forces 13 101 14 [3,1,13,10,8,0,6,0,11,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step443961 : Forces 13 101 16 [3,1,0,10,8,13,6,0,11,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step443962 : Forces 13 101 16 [3,1,15,10,8,13,6,0,11,5,7,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step443963 : Forces 13 101 16 [3,1,0,10,8,13,6,15,11,5,7,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step430928 : Forces 13 101 15 [3,1,0,10,8,13,6,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step443961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400903 : Forces 13 101 14 [3,1,0,10,8,13,6,0,11,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430928
  decide +kernel

theorem step443964 : Forces 13 101 16 [3,1,0,10,8,0,6,13,11,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step443965 : Forces 13 101 16 [3,1,15,10,8,0,6,13,11,5,7,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step443966 : Forces 13 101 16 [3,1,0,10,8,15,6,13,11,5,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step430929 : Forces 13 101 15 [3,1,0,10,8,0,6,13,11,5,7,2] [] Required := by
  refine splitGap ?_ step443964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443965⟩, True.intro⟩, True.intro⟩, step443966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400904 : Forces 13 101 14 [3,1,0,10,8,0,6,13,11,5,7,2] [] Required := by
  refine advance 9 12 ?_ step430929
  decide +kernel

theorem step342869 : Forces 13 101 13 [3,1,0,10,8,0,6,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step400901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400902⟩, True.intro⟩, True.intro⟩, step400903⟩, True.intro⟩, step400904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246744 : Forces 13 101 12 [3,1,0,10,8,0,6,0,11,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342869
  decide +kernel

theorem step161728 : Forces 13 101 11 [3,1,0,10,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step246740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246741⟩, True.intro⟩, True.intro⟩, step246742⟩, True.intro⟩, step246743⟩, step246744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161729 : Forces 13 101 11 [3,1,0,0,8,10,6,0,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step246745 : Forces 13 101 12 [3,1,0,0,8,0,6,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step246746 : Forces 13 101 12 [3,1,11,0,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step400905 : Forces 13 101 14 [3,1,0,11,8,0,6,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400906 : Forces 13 101 14 [3,1,13,11,8,0,6,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step400907 : Forces 13 101 14 [3,1,0,11,8,13,6,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step400908 : Forces 13 101 14 [3,1,0,11,8,0,6,10,13,5,7,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step342870 : Forces 13 101 13 [3,1,0,11,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step400905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400906⟩, True.intro⟩, True.intro⟩, step400907⟩, True.intro⟩, True.intro⟩, step400908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246747 : Forces 13 101 12 [3,1,0,11,8,0,6,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step342870
  decide +kernel

theorem step246748 : Forces 13 101 12 [3,1,0,0,8,11,6,10,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x14948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step246749 : Forces 13 101 12 [3,1,0,0,8,0,6,10,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161730 : Forces 13 101 11 [3,1,0,0,8,0,6,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step246745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246746⟩, step246747⟩, True.intro⟩, step246748⟩, True.intro⟩, True.intro⟩, step246749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161731 : Forces 13 101 11 [3,1,0,0,8,0,6,0,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96748 : Forces 13 101 10 [3,1,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step161726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161727⟩, step161728⟩, True.intro⟩, step161729⟩, True.intro⟩, step161730⟩, step161731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47150 : Forces 13 101 9 [3,1,0,0,8,0,6,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step96748
  decide +kernel

theorem step47151 : Forces 13 101 9 [3,1,0,0,0,8,6,0,0,5,7,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step47152 : Forces 13 101 9 [3,1,0,0,0,0,6,8,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step47153 : Forces 13 101 9 [3,1,0,0,0,0,6,0,8,5,7,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20538 : Forces 13 101 8 [3,1,0,0,0,0,6,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step47147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47148⟩, step47149⟩, step47150⟩, step47151⟩, True.intro⟩, step47152⟩, step47153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20539 : Forces 13 101 8 [3,1,0,0,0,0,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20540 : Forces 13 101 8 [3,1,7,0,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 80 [(1,p 0xc98b51931282a9a268c41862082902),(1,p 0xc98b51931282a8a268a41852082902),(11,p 0xc98b51529282289a58841842082102),(5,p 0xc98b51525282269a2108),(9,p 0x79a294a),(8,p 0x294a)] ?_
  decide +kernel

end Pure13L101
