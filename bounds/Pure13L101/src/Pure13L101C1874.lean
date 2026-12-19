import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93949 : Forces 13 101 10 [3,1,0,0,0,0,6,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step93950 : Forces 13 101 10 [3,1,9,0,0,0,6,8,0,0,2,5] [] Required := by
  refine priced 5 [(1,p 0x32b92940949c89e58841842082102)] ?_
  decide +kernel

theorem step157929 : Forces 13 101 11 [3,1,0,9,0,0,6,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step157930 : Forces 13 101 11 [3,1,10,9,0,0,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241066 : Forces 13 101 12 [3,1,0,9,10,0,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241067 : Forces 13 101 12 [3,1,11,9,10,0,6,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step336608 : Forces 13 101 13 [3,1,0,9,10,11,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336609 : Forces 13 101 13 [3,1,12,9,10,11,6,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step336610 : Forces 13 101 13 [3,1,0,9,10,11,6,8,12,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e2c518828c2),(741,p 0x64c5245a902c518828c2)] ?_
  decide +kernel

theorem step336611 : Forces 13 101 13 [3,1,0,9,10,11,6,8,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step241068 : Forces 13 101 12 [3,1,0,9,10,11,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336610⟩, step336611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241069 : Forces 13 101 12 [3,1,0,9,10,0,6,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336612 : Forces 13 101 13 [3,1,0,9,10,0,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step336613 : Forces 13 101 13 [3,1,12,9,10,0,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336614 : Forces 13 101 13 [3,1,0,9,10,12,6,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336615 : Forces 13 101 13 [3,1,0,9,10,0,6,8,12,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step241070 : Forces 13 101 12 [3,1,0,9,10,0,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step336612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336613⟩, True.intro⟩, True.intro⟩, step336614⟩, True.intro⟩, True.intro⟩, step336615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157931 : Forces 13 101 11 [3,1,0,9,10,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step241066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241067⟩, True.intro⟩, True.intro⟩, step241068⟩, True.intro⟩, True.intro⟩, step241069⟩, step241070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241071 : Forces 13 101 12 [3,1,0,9,0,10,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241072 : Forces 13 101 12 [3,1,11,9,0,10,6,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step336616 : Forces 13 101 13 [3,1,0,9,11,10,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336617 : Forces 13 101 13 [3,1,12,9,11,10,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336618 : Forces 13 101 13 [3,1,0,9,11,10,6,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336619 : Forces 13 101 13 [3,1,0,9,11,10,6,8,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241073 : Forces 13 101 12 [3,1,0,9,11,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336618⟩, step336619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336620 : Forces 13 101 13 [3,1,0,9,0,10,6,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336621 : Forces 13 101 13 [3,1,12,9,0,10,6,8,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step397432 : Forces 13 101 14 [3,1,0,9,12,10,6,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397433 : Forces 13 101 14 [3,1,13,9,12,10,6,8,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step397434 : Forces 13 101 14 [3,1,0,9,12,10,6,8,11,13,2,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step336622 : Forces 13 101 13 [3,1,0,9,12,10,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step397432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336623 : Forces 13 101 13 [3,1,0,9,0,10,6,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241074 : Forces 13 101 12 [3,1,0,9,0,10,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step336620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336621⟩, True.intro⟩, step336622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336624 : Forces 13 101 13 [3,1,0,9,0,10,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step336625 : Forces 13 101 13 [3,1,12,9,0,10,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443438 : Forces 13 101 16 [3,1,0,9,12,10,6,8,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443439 : Forces 13 101 16 [3,1,15,9,12,10,6,8,0,11,2,5] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step443440 : Forces 13 101 16 [3,1,0,9,12,10,6,8,15,11,2,5] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step429651 : Forces 13 101 15 [3,1,0,9,12,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step443438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397435 : Forces 13 101 14 [3,1,0,9,12,10,6,8,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step429651
  decide +kernel

theorem step336626 : Forces 13 101 13 [3,1,0,9,12,10,6,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397435
  decide +kernel

theorem step336627 : Forces 13 101 13 [3,1,0,9,0,10,6,8,12,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step241075 : Forces 13 101 12 [3,1,0,9,0,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step336624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336625⟩, True.intro⟩, step336626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157932 : Forces 13 101 11 [3,1,0,9,0,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step241071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241072⟩, True.intro⟩, step241073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241074⟩, step241075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241076 : Forces 13 101 12 [3,1,0,9,0,0,6,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241077 : Forces 13 101 12 [3,1,11,9,0,0,6,8,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step241078 : Forces 13 101 12 [3,1,0,9,11,0,6,8,10,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step336628 : Forces 13 101 13 [3,1,0,9,0,11,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336629 : Forces 13 101 13 [3,1,12,9,0,11,6,8,10,0,2,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step397436 : Forces 13 101 14 [3,1,0,9,12,11,6,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397437 : Forces 13 101 14 [3,1,13,9,12,11,6,8,10,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step397438 : Forces 13 101 14 [3,1,0,9,12,11,6,8,10,13,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step336630 : Forces 13 101 13 [3,1,0,9,12,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step397436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336631 : Forces 13 101 13 [3,1,0,9,0,11,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241079 : Forces 13 101 12 [3,1,0,9,0,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336629⟩, True.intro⟩, step336630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241080 : Forces 13 101 12 [3,1,0,9,0,0,6,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157933 : Forces 13 101 11 [3,1,0,9,0,0,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step241076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241077⟩, True.intro⟩, step241078⟩, step241079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241081 : Forces 13 101 12 [3,1,0,9,0,0,6,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step241082 : Forces 13 101 12 [3,1,11,9,0,0,6,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step241083 : Forces 13 101 12 [3,1,0,9,11,0,6,8,0,10,2,5] [] Required := by
  refine priced 10003 [(741,p 0x64c4a05a4e4c831439882c518828c2),(1111,p 0x94a4398c1c318818c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step241084 : Forces 13 101 12 [3,1,0,9,0,11,6,8,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step241085 : Forces 13 101 12 [3,1,0,9,0,0,6,8,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157934 : Forces 13 101 11 [3,1,0,9,0,0,6,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step241081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241082⟩, True.intro⟩, step241083⟩, step241084⟩, True.intro⟩, True.intro⟩, step241085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93951 : Forces 13 101 10 [3,1,0,9,0,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157930⟩, True.intro⟩, step157931⟩, step157932⟩, True.intro⟩, True.intro⟩, step157933⟩, step157934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157935 : Forces 13 101 11 [3,1,0,0,9,0,6,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157936 : Forces 13 101 11 [3,1,10,0,9,0,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241086 : Forces 13 101 12 [3,1,0,10,9,0,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step241087 : Forces 13 101 12 [3,1,11,10,9,0,6,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step336632 : Forces 13 101 13 [3,1,0,10,9,11,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336633 : Forces 13 101 13 [3,1,12,10,9,11,6,8,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step336634 : Forces 13 101 13 [3,1,0,10,9,11,6,8,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step336635 : Forces 13 101 13 [3,1,0,10,9,11,6,8,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step241088 : Forces 13 101 12 [3,1,0,10,9,11,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336634⟩, step336635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241089 : Forces 13 101 12 [3,1,0,10,9,0,6,8,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step336636 : Forces 13 101 13 [3,1,0,10,9,0,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step336637 : Forces 13 101 13 [3,1,12,10,9,0,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step336638 : Forces 13 101 13 [3,1,0,10,9,12,6,8,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step336639 : Forces 13 101 13 [3,1,0,10,9,0,6,8,12,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step241090 : Forces 13 101 12 [3,1,0,10,9,0,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step336636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336637⟩, True.intro⟩, True.intro⟩, step336638⟩, True.intro⟩, True.intro⟩, step336639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157937 : Forces 13 101 11 [3,1,0,10,9,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step241086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241087⟩, True.intro⟩, True.intro⟩, step241088⟩, True.intro⟩, True.intro⟩, step241089⟩, step241090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241091 : Forces 13 101 12 [3,1,0,0,9,10,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241092 : Forces 13 101 12 [3,1,11,0,9,10,6,8,0,0,2,5] [] Required := by
  refine priced 10002 [(1429,p 0x32992940949c58841842082102),(2857,p 0x174c94a02108)] ?_
  decide +kernel

theorem step336640 : Forces 13 101 13 [3,1,0,11,9,10,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336641 : Forces 13 101 13 [3,1,12,11,9,10,6,8,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step336642 : Forces 13 101 13 [3,1,0,11,9,10,6,8,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step336643 : Forces 13 101 13 [3,1,0,11,9,10,6,8,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241093 : Forces 13 101 12 [3,1,0,11,9,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336642⟩, step336643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241094 : Forces 13 101 12 [3,1,0,0,9,10,6,8,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step336644 : Forces 13 101 13 [3,1,0,0,9,10,6,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step336645 : Forces 13 101 13 [3,1,12,0,9,10,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443441 : Forces 13 101 16 [3,1,0,12,9,10,6,8,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443442 : Forces 13 101 16 [3,1,15,12,9,10,6,8,0,11,2,5] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step443443 : Forces 13 101 16 [3,1,0,12,9,10,6,8,15,11,2,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step429652 : Forces 13 101 15 [3,1,0,12,9,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step443441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397439 : Forces 13 101 14 [3,1,0,12,9,10,6,8,0,11,2,5] [] Required := by
  refine advance 6 8 ?_ step429652
  decide +kernel

theorem step336646 : Forces 13 101 13 [3,1,0,12,9,10,6,8,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step397439
  decide +kernel

theorem step336647 : Forces 13 101 13 [3,1,0,0,9,10,6,8,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step241095 : Forces 13 101 12 [3,1,0,0,9,10,6,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step336644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336645⟩, step336646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157938 : Forces 13 101 11 [3,1,0,0,9,10,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step241091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241092⟩, step241093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241094⟩, step241095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241096 : Forces 13 101 12 [3,1,0,0,9,0,6,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step241097 : Forces 13 101 12 [3,1,11,0,9,0,6,8,10,0,2,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c5205a8e4c831478a41852082902),(769,p 0x16a5073182108),(1539,p 0x63182108)] ?_
  decide +kernel

theorem step241098 : Forces 13 101 12 [3,1,0,11,9,0,6,8,10,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step336648 : Forces 13 101 13 [3,1,0,0,9,11,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336649 : Forces 13 101 13 [3,1,12,0,9,11,6,8,10,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step336650 : Forces 13 101 13 [3,1,0,12,9,11,6,8,10,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336651 : Forces 13 101 13 [3,1,0,0,9,11,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241099 : Forces 13 101 12 [3,1,0,0,9,11,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336649⟩, step336650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241100 : Forces 13 101 12 [3,1,0,0,9,0,6,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157939 : Forces 13 101 11 [3,1,0,0,9,0,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step241096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241097⟩, step241098⟩, True.intro⟩, step241099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157940 : Forces 13 101 11 [3,1,0,0,9,0,6,8,0,10,2,5] [] Required := by
  refine priced 10003 [(741,p 0xc98940b49c990628f2c518828c2),(1111,p 0x94a478c628b1c318818c2)] ?_
  decide +kernel

theorem step93952 : Forces 13 101 10 [3,1,0,0,9,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157936⟩, step157937⟩, True.intro⟩, step157938⟩, True.intro⟩, True.intro⟩, step157939⟩, step157940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157941 : Forces 13 101 11 [3,1,0,0,0,9,6,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step157942 : Forces 13 101 11 [3,1,10,0,0,9,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241101 : Forces 13 101 12 [3,1,0,10,0,9,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step241102 : Forces 13 101 12 [3,1,11,10,0,9,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336652 : Forces 13 101 13 [3,1,0,10,11,9,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336653 : Forces 13 101 13 [3,1,12,10,11,9,6,8,0,0,2,5] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step336654 : Forces 13 101 13 [3,1,0,10,11,9,6,8,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step336655 : Forces 13 101 13 [3,1,0,10,11,9,6,8,0,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241103 : Forces 13 101 12 [3,1,0,10,11,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336654⟩, step336655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336656 : Forces 13 101 13 [3,1,0,10,0,9,6,8,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336657 : Forces 13 101 13 [3,1,12,10,0,9,6,8,11,0,2,5] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step397440 : Forces 13 101 14 [3,1,0,10,12,9,6,8,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397441 : Forces 13 101 14 [3,1,13,10,12,9,6,8,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step397442 : Forces 13 101 14 [3,1,0,10,12,9,6,8,11,13,2,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step336658 : Forces 13 101 13 [3,1,0,10,12,9,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step397440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336659 : Forces 13 101 13 [3,1,0,10,0,9,6,8,11,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step241104 : Forces 13 101 12 [3,1,0,10,0,9,6,8,11,0,2,5] [] Required := by
  refine splitGap ?_ step336656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336657⟩, True.intro⟩, step336658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241105 : Forces 13 101 12 [3,1,0,10,0,9,6,8,0,11,2,5] [] Required := by
  refine priced 2 [(1,p 0x4a5214a50e18c4),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step157943 : Forces 13 101 11 [3,1,0,10,0,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step241101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241102⟩, True.intro⟩, step241103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241104⟩, step241105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241106 : Forces 13 101 12 [3,1,0,0,10,9,6,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step241107 : Forces 13 101 12 [3,1,11,0,10,9,6,8,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336660 : Forces 13 101 13 [3,1,0,11,10,9,6,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step336661 : Forces 13 101 13 [3,1,12,11,10,9,6,8,0,0,2,5] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step397443 : Forces 13 101 14 [3,1,0,11,10,9,6,8,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397444 : Forces 13 101 14 [3,1,13,11,10,9,6,8,12,0,2,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step397445 : Forces 13 101 14 [3,1,0,11,10,9,6,8,12,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step336662 : Forces 13 101 13 [3,1,0,11,10,9,6,8,12,0,2,5] [] Required := by
  refine splitGap ?_ step397443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336663 : Forces 13 101 13 [3,1,0,11,10,9,6,8,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241108 : Forces 13 101 12 [3,1,0,11,10,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step336660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336662⟩, step336663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241109 : Forces 13 101 12 [3,1,0,0,10,9,6,8,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step241110 : Forces 13 101 12 [3,1,0,0,10,9,6,8,0,11,2,5] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step157944 : Forces 13 101 11 [3,1,0,0,10,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step241106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241107⟩, step241108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241109⟩, step241110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241111 : Forces 13 101 12 [3,1,0,0,0,9,6,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241112 : Forces 13 101 12 [3,1,11,0,0,9,6,8,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step336664 : Forces 13 101 13 [3,1,0,11,0,9,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336665 : Forces 13 101 13 [3,1,12,11,0,9,6,8,10,0,2,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step336666 : Forces 13 101 13 [3,1,0,11,12,9,6,8,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336667 : Forces 13 101 13 [3,1,0,11,0,9,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241113 : Forces 13 101 12 [3,1,0,11,0,9,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336665⟩, True.intro⟩, step336666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336668 : Forces 13 101 13 [3,1,0,0,11,9,6,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336669 : Forces 13 101 13 [3,1,12,0,11,9,6,8,10,0,2,5] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step336670 : Forces 13 101 13 [3,1,0,12,11,9,6,8,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step336671 : Forces 13 101 13 [3,1,0,0,11,9,6,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241114 : Forces 13 101 12 [3,1,0,0,11,9,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step336668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336669⟩, step336670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241115 : Forces 13 101 12 [3,1,0,0,0,9,6,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157945 : Forces 13 101 11 [3,1,0,0,0,9,6,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step241111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241112⟩, step241113⟩, step241114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157946 : Forces 13 101 11 [3,1,0,0,0,9,6,8,0,10,2,5] [] Required := by
  refine priced 2 [(1,p 0x25291648e18c4),(1,p 0x2529162108)] ?_
  decide +kernel

theorem step93953 : Forces 13 101 10 [3,1,0,0,0,9,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157942⟩, step157943⟩, step157944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157945⟩, step157946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157947 : Forces 13 101 11 [3,1,0,0,0,0,6,8,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157948 : Forces 13 101 11 [3,1,10,0,0,0,6,8,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step241116 : Forces 13 101 12 [3,1,0,10,0,0,6,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step241117 : Forces 13 101 12 [3,1,11,10,0,0,6,8,9,0,2,5] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step241118 : Forces 13 101 12 [3,1,0,10,11,0,6,8,9,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step241119 : Forces 13 101 12 [3,1,0,10,0,11,6,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241120 : Forces 13 101 12 [3,1,0,10,0,0,6,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157949 : Forces 13 101 11 [3,1,0,10,0,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step241116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241117⟩, True.intro⟩, step241118⟩, step241119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241121 : Forces 13 101 12 [3,1,0,0,10,0,6,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step241122 : Forces 13 101 12 [3,1,11,0,10,0,6,8,9,0,2,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c5205a8e4c831478a41852082902),(769,p 0x16a5073182108),(1539,p 0x63182108)] ?_
  decide +kernel

theorem step241123 : Forces 13 101 12 [3,1,0,11,10,0,6,8,9,0,2,5] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step241124 : Forces 13 101 12 [3,1,0,0,10,11,6,8,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241125 : Forces 13 101 12 [3,1,0,0,10,0,6,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157950 : Forces 13 101 11 [3,1,0,0,10,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step241121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241122⟩, step241123⟩, True.intro⟩, step241124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241126 : Forces 13 101 12 [3,1,0,0,0,10,6,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241127 : Forces 13 101 12 [3,1,11,0,0,10,6,8,9,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step336672 : Forces 13 101 13 [3,1,0,11,0,10,6,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336673 : Forces 13 101 13 [3,1,12,11,0,10,6,8,9,0,2,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step336674 : Forces 13 101 13 [3,1,0,11,12,10,6,8,9,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step336675 : Forces 13 101 13 [3,1,0,11,0,10,6,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241128 : Forces 13 101 12 [3,1,0,11,0,10,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step336672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336673⟩, True.intro⟩, step336674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336676 : Forces 13 101 13 [3,1,0,0,11,10,6,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336677 : Forces 13 101 13 [3,1,12,0,11,10,6,8,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step336678 : Forces 13 101 13 [3,1,0,12,11,10,6,8,9,0,2,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step336679 : Forces 13 101 13 [3,1,0,0,11,10,6,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step241129 : Forces 13 101 12 [3,1,0,0,11,10,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step336676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336677⟩, step336678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241130 : Forces 13 101 12 [3,1,0,0,0,10,6,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step157951 : Forces 13 101 11 [3,1,0,0,0,10,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step241126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241127⟩, step241128⟩, step241129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157952 : Forces 13 101 11 [3,1,0,0,0,0,6,8,9,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93954 : Forces 13 101 10 [3,1,0,0,0,0,6,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step157947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157948⟩, step157949⟩, step157950⟩, step157951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93955 : Forces 13 101 10 [3,1,0,0,0,0,6,8,0,9,2,5] [] Required := by
  refine priced 9998 [(588,p 0x19312818939344f2c518828c2),(2353,p 0x94a479648e18c4)] ?_
  decide +kernel

theorem step45794 : Forces 13 101 9 [3,1,0,0,0,0,6,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step93949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93950⟩, step93951⟩, step93952⟩, step93953⟩, True.intro⟩, True.intro⟩, step93954⟩, step93955⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
