import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31709 : Forces 13 101 9 [1,3,0,5,0,6,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step31710 : Forces 13 101 9 [1,3,8,5,0,6,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step31711 : Forces 13 101 9 [1,3,0,5,8,6,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step67150 : Forces 13 101 10 [1,3,0,5,0,6,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step67151 : Forces 13 101 10 [1,3,9,5,0,6,8,7,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step67152 : Forces 13 101 10 [1,3,0,5,9,6,8,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step122836 : Forces 13 101 11 [1,3,0,5,0,6,8,7,9,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step122837 : Forces 13 101 11 [1,3,10,5,0,6,8,7,9,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step122838 : Forces 13 101 11 [1,3,0,5,10,6,8,7,9,0,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step122839 : Forces 13 101 11 [1,3,0,5,0,6,8,7,9,10,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196419 : Forces 13 101 12 [1,3,0,5,0,6,8,7,9,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196420 : Forces 13 101 12 [1,3,11,5,0,6,8,7,9,0,10,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196421 : Forces 13 101 12 [1,3,0,5,11,6,8,7,9,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step196422 : Forces 13 101 12 [1,3,0,5,0,6,8,7,9,11,10,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step122840 : Forces 13 101 11 [1,3,0,5,0,6,8,7,9,0,10,2] [] Required := by
  refine splitGap ?_ step196419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196420⟩, True.intro⟩, step196421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67153 : Forces 13 101 10 [1,3,0,5,0,6,8,7,9,0,0,2] [] Required := by
  refine splitGap ?_ step122836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122837⟩, True.intro⟩, step122838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122839⟩, step122840⟩, True.intro⟩
  decide +kernel

theorem step122841 : Forces 13 101 11 [1,3,0,5,0,6,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step122842 : Forces 13 101 11 [1,3,10,5,0,6,8,7,0,9,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step122843 : Forces 13 101 11 [1,3,0,5,10,6,8,7,0,9,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step122844 : Forces 13 101 11 [1,3,0,5,0,6,8,7,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step122845 : Forces 13 101 11 [1,3,0,5,0,6,8,7,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67154 : Forces 13 101 10 [1,3,0,5,0,6,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step122841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122842⟩, True.intro⟩, step122843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122844⟩, True.intro⟩, step122845⟩, True.intro⟩
  decide +kernel

theorem step122846 : Forces 13 101 11 [1,3,0,5,0,6,8,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step122847 : Forces 13 101 11 [1,3,10,5,0,6,8,7,0,0,9,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step122848 : Forces 13 101 11 [1,3,0,5,10,6,8,7,0,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step285686 : Forces 13 101 13 [1,3,0,5,0,6,8,7,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285687 : Forces 13 101 13 [1,3,12,5,0,6,8,7,10,0,9,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step285688 : Forces 13 101 13 [1,3,0,5,12,6,8,7,10,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step285689 : Forces 13 101 13 [1,3,0,5,0,6,8,7,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step196423 : Forces 13 101 12 [1,3,0,5,0,6,8,7,10,0,9,2] [] Required := by
  refine splitGap ?_ step285686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285687⟩, True.intro⟩, step285688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122849 : Forces 13 101 11 [1,3,0,5,0,6,8,7,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196423
  decide +kernel

theorem step122850 : Forces 13 101 11 [1,3,0,5,0,6,8,7,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67155 : Forces 13 101 10 [1,3,0,5,0,6,8,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step122846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122847⟩, True.intro⟩, step122848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122849⟩, step122850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31712 : Forces 13 101 9 [1,3,0,5,0,6,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step67150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67151⟩, True.intro⟩, step67152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67153⟩, step67154⟩, step67155⟩, True.intro⟩
  decide +kernel

theorem step67156 : Forces 13 101 10 [1,3,0,5,0,6,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67157 : Forces 13 101 10 [1,3,9,5,0,6,0,7,8,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x32c98a48c520a9473111ca40c51862883142),(357,p 0x659294914a41320e61a2948),(1429,p 0xc98a5111ce61a2948)] ?_
  decide +kernel

theorem step67158 : Forces 13 101 10 [1,3,0,5,9,6,0,7,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step67159 : Forces 13 101 10 [1,3,0,5,0,6,9,7,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step122851 : Forces 13 101 11 [1,3,0,5,0,6,0,7,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122852 : Forces 13 101 11 [1,3,10,5,0,6,0,7,8,9,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step122853 : Forces 13 101 11 [1,3,0,5,10,6,0,7,8,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step122854 : Forces 13 101 11 [1,3,0,5,0,6,10,7,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step196424 : Forces 13 101 12 [1,3,0,5,0,6,0,7,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196425 : Forces 13 101 12 [1,3,11,5,0,6,0,7,8,9,10,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step196426 : Forces 13 101 12 [1,3,0,5,11,6,0,7,8,9,10,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step196427 : Forces 13 101 12 [1,3,0,5,0,6,11,7,8,9,10,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step122855 : Forces 13 101 11 [1,3,0,5,0,6,0,7,8,9,10,2] [] Required := by
  refine splitGap ?_ step196424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196425⟩, True.intro⟩, step196426⟩, True.intro⟩, step196427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67160 : Forces 13 101 10 [1,3,0,5,0,6,0,7,8,9,0,2] [] Required := by
  refine splitGap ?_ step122851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122852⟩, True.intro⟩, step122853⟩, True.intro⟩, step122854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122855⟩, True.intro⟩
  decide +kernel

theorem step122856 : Forces 13 101 11 [1,3,0,5,0,6,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122857 : Forces 13 101 11 [1,3,10,5,0,6,0,7,8,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step122858 : Forces 13 101 11 [1,3,0,5,10,6,0,7,8,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step285690 : Forces 13 101 13 [1,3,0,5,0,6,10,7,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285691 : Forces 13 101 13 [1,3,12,5,0,6,10,7,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step285692 : Forces 13 101 13 [1,3,0,5,12,6,10,7,8,0,9,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step285693 : Forces 13 101 13 [1,3,0,5,0,6,10,7,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step196428 : Forces 13 101 12 [1,3,0,5,0,6,10,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step285690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285691⟩, True.intro⟩, step285692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122859 : Forces 13 101 11 [1,3,0,5,0,6,10,7,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196428
  decide +kernel

theorem step285694 : Forces 13 101 13 [1,3,0,5,0,6,0,7,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285695 : Forces 13 101 13 [1,3,12,5,0,6,0,7,8,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285696 : Forces 13 101 13 [1,3,0,5,12,6,0,7,8,10,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step285697 : Forces 13 101 13 [1,3,0,5,0,6,12,7,8,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step196429 : Forces 13 101 12 [1,3,0,5,0,6,0,7,8,10,9,2] [] Required := by
  refine splitGap ?_ step285694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285695⟩, True.intro⟩, step285696⟩, True.intro⟩, step285697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122860 : Forces 13 101 11 [1,3,0,5,0,6,0,7,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196429
  decide +kernel

theorem step67161 : Forces 13 101 10 [1,3,0,5,0,6,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step122856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122857⟩, True.intro⟩, step122858⟩, True.intro⟩, step122859⟩, True.intro⟩, True.intro⟩, step122860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31713 : Forces 13 101 9 [1,3,0,5,0,6,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step67156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67157⟩, True.intro⟩, step67158⟩, True.intro⟩, step67159⟩, True.intro⟩, True.intro⟩, step67160⟩, step67161⟩, True.intro⟩
  decide +kernel

theorem step67162 : Forces 13 101 10 [1,3,0,5,0,6,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67163 : Forces 13 101 10 [1,3,9,5,0,6,0,7,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step67164 : Forces 13 101 10 [1,3,0,5,9,6,0,7,0,8,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step122861 : Forces 13 101 11 [1,3,0,5,0,6,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step122862 : Forces 13 101 11 [1,3,10,5,0,6,9,7,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step122863 : Forces 13 101 11 [1,3,0,5,10,6,9,7,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step122864 : Forces 13 101 11 [1,3,0,5,0,6,9,7,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196430 : Forces 13 101 12 [1,3,0,5,0,6,9,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196431 : Forces 13 101 12 [1,3,11,5,0,6,9,7,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196432 : Forces 13 101 12 [1,3,0,5,11,6,9,7,0,8,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step196433 : Forces 13 101 12 [1,3,0,5,0,6,9,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step122865 : Forces 13 101 11 [1,3,0,5,0,6,9,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step196430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196431⟩, True.intro⟩, step196432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67165 : Forces 13 101 10 [1,3,0,5,0,6,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step122861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122862⟩, True.intro⟩, step122863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122864⟩, True.intro⟩, step122865⟩, True.intro⟩
  decide +kernel

theorem step122866 : Forces 13 101 11 [1,3,0,5,0,6,0,7,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122867 : Forces 13 101 11 [1,3,10,5,0,6,0,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a099273111ca40a51852882942),(1,p 0x19316a18b49320e61e3148),(1,p 0xc98b5111ce61a2948)] ?_
  decide +kernel

theorem step122868 : Forces 13 101 11 [1,3,0,5,10,6,0,7,9,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step122869 : Forces 13 101 11 [1,3,0,5,0,6,10,7,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step196434 : Forces 13 101 12 [1,3,0,5,0,6,0,7,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196435 : Forces 13 101 12 [1,3,11,5,0,6,0,7,9,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196436 : Forces 13 101 12 [1,3,0,5,11,6,0,7,9,8,10,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step196437 : Forces 13 101 12 [1,3,0,5,0,6,11,7,9,8,10,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step122870 : Forces 13 101 11 [1,3,0,5,0,6,0,7,9,8,10,2] [] Required := by
  refine splitGap ?_ step196434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196435⟩, True.intro⟩, step196436⟩, True.intro⟩, step196437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67166 : Forces 13 101 10 [1,3,0,5,0,6,0,7,9,8,0,2] [] Required := by
  refine splitGap ?_ step122866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122867⟩, True.intro⟩, step122868⟩, True.intro⟩, step122869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122870⟩, True.intro⟩
  decide +kernel

theorem step122871 : Forces 13 101 11 [1,3,0,5,0,6,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122872 : Forces 13 101 11 [1,3,10,5,0,6,0,7,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step285698 : Forces 13 101 13 [1,3,0,5,10,6,0,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step285699 : Forces 13 101 13 [1,3,12,5,10,6,0,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285700 : Forces 13 101 13 [1,3,0,5,10,6,12,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step285701 : Forces 13 101 13 [1,3,0,5,10,6,0,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step196438 : Forces 13 101 12 [1,3,0,5,10,6,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step285698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285700⟩, True.intro⟩, step285701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122873 : Forces 13 101 11 [1,3,0,5,10,6,0,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196438
  decide +kernel

theorem step122874 : Forces 13 101 11 [1,3,0,5,0,6,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step122875 : Forces 13 101 11 [1,3,0,5,0,6,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67167 : Forces 13 101 10 [1,3,0,5,0,6,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step122871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122872⟩, True.intro⟩, step122873⟩, True.intro⟩, step122874⟩, True.intro⟩, step122875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31714 : Forces 13 101 9 [1,3,0,5,0,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step67162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67163⟩, True.intro⟩, step67164⟩, True.intro⟩, step67165⟩, True.intro⟩, step67166⟩, True.intro⟩, step67167⟩, True.intro⟩
  decide +kernel

theorem step67168 : Forces 13 101 10 [1,3,0,5,0,6,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67169 : Forces 13 101 10 [1,3,9,5,0,6,0,7,0,0,8,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0992730f18a40c51852882942),(1333,p 0x32992941120e61a2948),(667,p 0x4a52)] ?_
  decide +kernel

theorem step196439 : Forces 13 101 12 [1,3,0,5,9,6,0,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step196440 : Forces 13 101 12 [1,3,11,5,9,6,0,7,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step196441 : Forces 13 101 12 [1,3,0,5,9,6,11,7,0,0,8,2] [] Required := by
  refine priced 9997 [(417,p 0x659312814938a4984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step196442 : Forces 13 101 12 [1,3,0,5,9,6,0,7,11,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step285702 : Forces 13 101 13 [1,3,0,5,9,6,0,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step285703 : Forces 13 101 13 [1,3,12,5,9,6,0,7,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285704 : Forces 13 101 13 [1,3,0,5,9,6,12,7,0,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step285705 : Forces 13 101 13 [1,3,0,5,9,6,0,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196443 : Forces 13 101 12 [1,3,0,5,9,6,0,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step285702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285704⟩, True.intro⟩, step285705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122876 : Forces 13 101 11 [1,3,0,5,9,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step196439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196441⟩, True.intro⟩, step196442⟩, step196443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67170 : Forces 13 101 10 [1,3,0,5,9,6,0,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122876
  decide +kernel

theorem step196444 : Forces 13 101 12 [1,3,0,5,0,6,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196445 : Forces 13 101 12 [1,3,11,5,0,6,9,7,0,0,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step196446 : Forces 13 101 12 [1,3,0,5,11,6,9,7,0,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step285706 : Forces 13 101 13 [1,3,0,5,0,6,9,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285707 : Forces 13 101 13 [1,3,12,5,0,6,9,7,11,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step285708 : Forces 13 101 13 [1,3,0,5,12,6,9,7,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285709 : Forces 13 101 13 [1,3,0,5,0,6,9,7,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196447 : Forces 13 101 12 [1,3,0,5,0,6,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step285706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285707⟩, True.intro⟩, step285708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285710 : Forces 13 101 13 [1,3,0,5,0,6,9,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step285711 : Forces 13 101 13 [1,3,12,5,0,6,9,7,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step366778 : Forces 13 101 14 [1,3,0,5,12,6,9,7,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366779 : Forces 13 101 14 [1,3,13,5,12,6,9,7,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366780 : Forces 13 101 14 [1,3,0,5,12,6,9,7,13,11,8,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step285712 : Forces 13 101 13 [1,3,0,5,12,6,9,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step366778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285713 : Forces 13 101 13 [1,3,0,5,0,6,9,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196448 : Forces 13 101 12 [1,3,0,5,0,6,9,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step285710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285711⟩, True.intro⟩, step285712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122877 : Forces 13 101 11 [1,3,0,5,0,6,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step196444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196445⟩, True.intro⟩, step196446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196447⟩, step196448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67171 : Forces 13 101 10 [1,3,0,5,0,6,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122877
  decide +kernel

theorem step196449 : Forces 13 101 12 [1,3,0,5,0,6,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196450 : Forces 13 101 12 [1,3,11,5,0,6,0,7,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196451 : Forces 13 101 12 [1,3,0,5,11,6,0,7,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step285714 : Forces 13 101 13 [1,3,0,5,0,6,11,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285715 : Forces 13 101 13 [1,3,12,5,0,6,11,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step285716 : Forces 13 101 13 [1,3,0,5,12,6,11,7,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step366781 : Forces 13 101 14 [1,3,0,5,0,6,11,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366782 : Forces 13 101 14 [1,3,13,5,0,6,11,7,9,12,8,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step366783 : Forces 13 101 14 [1,3,0,5,13,6,11,7,9,12,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step285717 : Forces 13 101 13 [1,3,0,5,0,6,11,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step366781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366782⟩, True.intro⟩, step366783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196452 : Forces 13 101 12 [1,3,0,5,0,6,11,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step285714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285715⟩, True.intro⟩, step285716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285718 : Forces 13 101 13 [1,3,0,5,0,6,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285719 : Forces 13 101 13 [1,3,12,5,0,6,0,7,9,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step366784 : Forces 13 101 14 [1,3,0,5,12,6,0,7,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step366785 : Forces 13 101 14 [1,3,13,5,12,6,0,7,9,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366786 : Forces 13 101 14 [1,3,0,5,12,6,13,7,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step285720 : Forces 13 101 13 [1,3,0,5,12,6,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step366784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285721 : Forces 13 101 13 [1,3,0,5,0,6,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step196453 : Forces 13 101 12 [1,3,0,5,0,6,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step285718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285719⟩, True.intro⟩, step285720⟩, True.intro⟩, step285721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122878 : Forces 13 101 11 [1,3,0,5,0,6,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step196449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196450⟩, True.intro⟩, step196451⟩, True.intro⟩, step196452⟩, True.intro⟩, True.intro⟩, step196453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67172 : Forces 13 101 10 [1,3,0,5,0,6,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122878
  decide +kernel

theorem step196454 : Forces 13 101 12 [1,3,0,5,0,6,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196455 : Forces 13 101 12 [1,3,11,5,0,6,0,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196456 : Forces 13 101 12 [1,3,0,5,11,6,0,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step196457 : Forces 13 101 12 [1,3,0,5,0,6,11,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step285722 : Forces 13 101 13 [1,3,0,5,0,6,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285723 : Forces 13 101 13 [1,3,12,5,0,6,0,7,11,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285724 : Forces 13 101 13 [1,3,0,5,12,6,0,7,11,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step285725 : Forces 13 101 13 [1,3,0,5,0,6,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step196458 : Forces 13 101 12 [1,3,0,5,0,6,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step285722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285723⟩, True.intro⟩, step285724⟩, True.intro⟩, step285725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122879 : Forces 13 101 11 [1,3,0,5,0,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step196454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196455⟩, True.intro⟩, step196456⟩, True.intro⟩, step196457⟩, True.intro⟩, step196458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67173 : Forces 13 101 10 [1,3,0,5,0,6,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step122879
  decide +kernel

theorem step31715 : Forces 13 101 9 [1,3,0,5,0,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step67168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67169⟩, True.intro⟩, step67170⟩, True.intro⟩, step67171⟩, True.intro⟩, step67172⟩, step67173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14343 : Forces 13 101 8 [1,3,0,5,0,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step31709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31710⟩, True.intro⟩, step31711⟩, True.intro⟩, step31712⟩, True.intro⟩, step31713⟩, step31714⟩, step31715⟩, True.intro⟩
  decide +kernel

end Pure13L101
