import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30610 : Forces 13 101 9 [1,0,0,4,0,0,7,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step119355 : Forces 13 101 11 [1,8,0,4,0,0,7,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step119356 : Forces 13 101 11 [1,8,10,4,0,0,7,6,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step189832 : Forces 13 101 12 [1,8,0,4,10,0,7,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step277552 : Forces 13 101 13 [1,8,11,4,10,0,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step277553 : Forces 13 101 13 [1,8,11,4,10,12,7,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step277554 : Forces 13 101 13 [1,8,11,4,10,0,7,6,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step277555 : Forces 13 101 13 [1,8,11,4,10,0,7,6,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189833 : Forces 13 101 12 [1,8,11,4,10,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277553⟩, True.intro⟩, True.intro⟩, step277554⟩, step277555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277556 : Forces 13 101 13 [1,8,0,4,10,11,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277557 : Forces 13 101 13 [1,8,12,4,10,11,7,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step277558 : Forces 13 101 13 [1,8,0,4,10,11,7,6,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step277559 : Forces 13 101 13 [1,8,0,4,10,11,7,6,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189834 : Forces 13 101 12 [1,8,0,4,10,11,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277558⟩, step277559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189835 : Forces 13 101 12 [1,8,0,4,10,0,7,6,11,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step189836 : Forces 13 101 12 [1,8,0,4,10,0,7,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119357 : Forces 13 101 11 [1,8,0,4,10,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189833⟩, True.intro⟩, True.intro⟩, step189834⟩, True.intro⟩, True.intro⟩, step189835⟩, step189836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189837 : Forces 13 101 12 [1,8,0,4,0,10,7,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189838 : Forces 13 101 12 [1,8,11,4,0,10,7,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step277560 : Forces 13 101 13 [1,8,0,4,11,10,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277561 : Forces 13 101 13 [1,8,12,4,11,10,7,6,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step277562 : Forces 13 101 13 [1,8,0,4,11,10,7,6,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step277563 : Forces 13 101 13 [1,8,0,4,11,10,7,6,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189839 : Forces 13 101 12 [1,8,0,4,11,10,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277562⟩, step277563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189840 : Forces 13 101 12 [1,8,0,4,0,10,7,6,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189841 : Forces 13 101 12 [1,8,0,4,0,10,7,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119358 : Forces 13 101 11 [1,8,0,4,0,10,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189838⟩, True.intro⟩, step189839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189840⟩, step189841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189842 : Forces 13 101 12 [1,8,0,4,0,0,7,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189843 : Forces 13 101 12 [1,8,11,4,0,0,7,6,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step189844 : Forces 13 101 12 [1,8,0,4,11,0,7,6,10,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step277564 : Forces 13 101 13 [1,8,0,4,0,11,7,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277565 : Forces 13 101 13 [1,8,12,4,0,11,7,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277566 : Forces 13 101 13 [1,8,0,4,12,11,7,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277567 : Forces 13 101 13 [1,8,0,4,0,11,7,6,10,12,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step189845 : Forces 13 101 12 [1,8,0,4,0,11,7,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277565⟩, True.intro⟩, step277566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189846 : Forces 13 101 12 [1,8,0,4,0,0,7,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119359 : Forces 13 101 11 [1,8,0,4,0,0,7,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step189842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189843⟩, True.intro⟩, step189844⟩, step189845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189847 : Forces 13 101 12 [1,8,0,4,0,0,7,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step189848 : Forces 13 101 12 [1,8,11,4,0,0,7,6,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189849 : Forces 13 101 12 [1,8,0,4,11,0,7,6,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step410685 : Forces 13 101 15 [1,8,0,4,0,11,7,6,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410686 : Forces 13 101 15 [1,8,14,4,0,11,7,6,0,10,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step410687 : Forces 13 101 15 [1,8,0,4,14,11,7,6,0,10,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step410688 : Forces 13 101 15 [1,8,0,4,0,11,7,6,14,10,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step362206 : Forces 13 101 14 [1,8,0,4,0,11,7,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step410685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410686⟩, True.intro⟩, step410687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277568 : Forces 13 101 13 [1,8,0,4,0,11,7,6,0,10,2,3] [] Required := by
  refine advance 6 8 ?_ step362206
  decide +kernel

theorem step189850 : Forces 13 101 12 [1,8,0,4,0,11,7,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277568
  decide +kernel

theorem step189851 : Forces 13 101 12 [1,8,0,4,0,0,7,6,11,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step119360 : Forces 13 101 11 [1,8,0,4,0,0,7,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step189847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189848⟩, True.intro⟩, step189849⟩, step189850⟩, True.intro⟩, True.intro⟩, step189851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64829 : Forces 13 101 10 [1,8,0,4,0,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119356⟩, True.intro⟩, step119357⟩, step119358⟩, True.intro⟩, True.intro⟩, step119359⟩, step119360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30611 : Forces 13 101 9 [1,8,0,4,0,0,7,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64829
  decide +kernel

theorem step64830 : Forces 13 101 10 [1,0,8,4,0,0,7,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64831 : Forces 13 101 10 [1,9,8,4,0,0,7,6,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step64832 : Forces 13 101 10 [1,0,8,4,9,0,7,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step119361 : Forces 13 101 11 [1,0,8,4,0,9,7,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119362 : Forces 13 101 11 [1,10,8,4,0,9,7,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step119363 : Forces 13 101 11 [1,0,8,4,10,9,7,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step119364 : Forces 13 101 11 [1,0,8,4,0,9,7,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step119365 : Forces 13 101 11 [1,0,8,4,0,9,7,6,0,10,2,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step64833 : Forces 13 101 10 [1,0,8,4,0,9,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119362⟩, True.intro⟩, True.intro⟩, step119363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119364⟩, step119365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64834 : Forces 13 101 10 [1,0,8,4,0,0,7,6,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step64835 : Forces 13 101 10 [1,0,8,4,0,0,7,6,0,9,2,3] [] Required := by
  refine priced 10001 [(508,p 0xc98940c49c9a241481ca3162882),(429,p 0xc94940949c89a294814a3122082),(391,p 0x4a523cb14a40e1882),(508,p 0xf14a50a1082),(391,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step30612 : Forces 13 101 9 [1,0,8,4,0,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64831⟩, True.intro⟩, True.intro⟩, step64832⟩, step64833⟩, True.intro⟩, True.intro⟩, step64834⟩, step64835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30613 : Forces 13 101 9 [1,0,0,4,8,0,7,6,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step64836 : Forces 13 101 10 [1,0,0,4,0,8,7,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step189852 : Forces 13 101 12 [1,9,0,4,0,8,7,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189853 : Forces 13 101 12 [1,9,11,4,0,8,7,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step189854 : Forces 13 101 12 [1,9,0,4,11,8,7,6,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step277569 : Forces 13 101 13 [1,9,0,4,0,8,7,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277570 : Forces 13 101 13 [1,9,12,4,0,8,7,6,11,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step277571 : Forces 13 101 13 [1,9,0,4,12,8,7,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step277572 : Forces 13 101 13 [1,9,0,4,0,8,7,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189855 : Forces 13 101 12 [1,9,0,4,0,8,7,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277570⟩, True.intro⟩, step277571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189856 : Forces 13 101 12 [1,9,0,4,0,8,7,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119366 : Forces 13 101 11 [1,9,0,4,0,8,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189853⟩, True.intro⟩, step189854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189855⟩, step189856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64837 : Forces 13 101 10 [1,9,0,4,0,8,7,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119366
  decide +kernel

theorem step64838 : Forces 13 101 10 [1,0,9,4,0,8,7,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64839 : Forces 13 101 10 [1,0,0,4,9,8,7,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step64840 : Forces 13 101 10 [1,0,0,4,0,8,7,6,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64841 : Forces 13 101 10 [1,0,0,4,0,8,7,6,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0xc98940b49c4a4c4482906922082),(1111,p 0x4a522c529048a1082),(1111,p 0x12948529448a1082),(1111,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step30614 : Forces 13 101 9 [1,0,0,4,0,8,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64837⟩, step64838⟩, True.intro⟩, step64839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64840⟩, step64841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64842 : Forces 13 101 10 [1,0,0,4,0,0,7,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step189857 : Forces 13 101 12 [1,9,0,4,0,0,7,6,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189858 : Forces 13 101 12 [1,9,11,4,0,0,7,6,8,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step189859 : Forces 13 101 12 [1,9,0,4,11,0,7,6,8,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step189860 : Forces 13 101 12 [1,9,0,4,0,11,7,6,8,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x64c5246290314722414834518828c2)] ?_
  decide +kernel

theorem step189861 : Forces 13 101 12 [1,9,0,4,0,0,7,6,8,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119367 : Forces 13 101 11 [1,9,0,4,0,0,7,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step189857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189858⟩, True.intro⟩, step189859⟩, step189860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64843 : Forces 13 101 10 [1,9,0,4,0,0,7,6,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119367
  decide +kernel

theorem step64844 : Forces 13 101 10 [1,0,9,4,0,0,7,6,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64845 : Forces 13 101 10 [1,0,0,4,9,0,7,6,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step64846 : Forces 13 101 10 [1,0,0,4,0,9,7,6,8,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64847 : Forces 13 101 10 [1,0,0,4,0,0,7,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30615 : Forces 13 101 9 [1,0,0,4,0,0,7,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step64842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64843⟩, step64844⟩, True.intro⟩, step64845⟩, step64846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30616 : Forces 13 101 9 [1,0,0,4,0,0,7,6,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step14027 : Forces 13 101 8 [1,0,0,4,0,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30611⟩, step30612⟩, True.intro⟩, step30613⟩, step30614⟩, True.intro⟩, True.intro⟩, step30615⟩, step30616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30617 : Forces 13 101 9 [1,0,0,4,0,0,0,6,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step119368 : Forces 13 101 11 [1,8,0,4,0,0,0,6,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step189862 : Forces 13 101 12 [1,8,10,4,0,0,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step189863 : Forces 13 101 12 [1,8,10,4,11,0,0,6,7,0,2,3] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step189864 : Forces 13 101 12 [1,8,10,4,0,11,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730f18a40c51852882942)] ?_
  decide +kernel

theorem step277573 : Forces 13 101 13 [1,8,10,4,0,0,11,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step277574 : Forces 13 101 13 [1,8,10,4,12,0,11,6,7,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c73143188),(1,p 0x318c)] ?_
  decide +kernel

theorem step277575 : Forces 13 101 13 [1,8,10,4,0,12,11,6,7,0,2,3] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step277576 : Forces 13 101 13 [1,8,10,4,0,0,11,6,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189865 : Forces 13 101 12 [1,8,10,4,0,0,11,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step277573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277574⟩, step277575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189866 : Forces 13 101 12 [1,8,10,4,0,0,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119369 : Forces 13 101 11 [1,8,10,4,0,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step189862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189863⟩, step189864⟩, step189865⟩, True.intro⟩, True.intro⟩, step189866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119370 : Forces 13 101 11 [1,8,0,4,10,0,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step189867 : Forces 13 101 12 [1,8,0,4,0,10,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277577 : Forces 13 101 13 [1,8,11,4,0,10,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277578 : Forces 13 101 13 [1,8,11,4,12,10,0,6,7,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step410689 : Forces 13 101 15 [1,8,11,4,0,10,12,6,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step410690 : Forces 13 101 15 [1,8,11,4,14,10,12,6,7,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step410691 : Forces 13 101 15 [1,8,11,4,0,10,12,6,7,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step362207 : Forces 13 101 14 [1,8,11,4,0,10,12,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step410689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277579 : Forces 13 101 13 [1,8,11,4,0,10,12,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step362207
  decide +kernel

theorem step277580 : Forces 13 101 13 [1,8,11,4,0,10,0,6,7,12,2,3] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step189868 : Forces 13 101 12 [1,8,11,4,0,10,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step277577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277578⟩, True.intro⟩, step277579⟩, True.intro⟩, True.intro⟩, step277580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189869 : Forces 13 101 12 [1,8,0,4,11,10,0,6,7,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step277581 : Forces 13 101 13 [1,8,0,4,0,10,11,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277582 : Forces 13 101 13 [1,8,12,4,0,10,11,6,7,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step277583 : Forces 13 101 13 [1,8,0,4,12,10,11,6,7,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step277584 : Forces 13 101 13 [1,8,0,4,0,10,11,6,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189870 : Forces 13 101 12 [1,8,0,4,0,10,11,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step277581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277582⟩, True.intro⟩, step277583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189871 : Forces 13 101 12 [1,8,0,4,0,10,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119371 : Forces 13 101 11 [1,8,0,4,0,10,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step189867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189868⟩, True.intro⟩, step189869⟩, True.intro⟩, step189870⟩, True.intro⟩, True.intro⟩, step189871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189872 : Forces 13 101 12 [1,8,0,4,0,0,10,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189873 : Forces 13 101 12 [1,8,11,4,0,0,10,6,7,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step189874 : Forces 13 101 12 [1,8,0,4,11,0,10,6,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step277585 : Forces 13 101 13 [1,8,0,4,0,11,10,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277586 : Forces 13 101 13 [1,8,12,4,0,11,10,6,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277587 : Forces 13 101 13 [1,8,0,4,12,11,10,6,7,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step277588 : Forces 13 101 13 [1,8,0,4,0,11,10,6,7,12,2,3] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step189875 : Forces 13 101 12 [1,8,0,4,0,11,10,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step277585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277586⟩, True.intro⟩, step277587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189876 : Forces 13 101 12 [1,8,0,4,0,0,10,6,7,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119372 : Forces 13 101 11 [1,8,0,4,0,0,10,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step189872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189873⟩, True.intro⟩, step189874⟩, step189875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119373 : Forces 13 101 11 [1,8,0,4,0,0,0,6,7,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step64848 : Forces 13 101 10 [1,8,0,4,0,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step119368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119369⟩, True.intro⟩, step119370⟩, step119371⟩, step119372⟩, True.intro⟩, True.intro⟩, step119373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30618 : Forces 13 101 9 [1,8,0,4,0,0,0,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64848
  decide +kernel

theorem step30619 : Forces 13 101 9 [1,0,8,4,0,0,0,6,7,0,2,3] [] Required := by
  refine priced 9998 [(806,p 0x32629231482699e394818a3162882),(323,p 0x32629229482699a314814a3122082),(161,p 0x18a51344b14a4122082),(323,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step30620 : Forces 13 101 9 [1,0,0,4,8,0,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step64849 : Forces 13 101 10 [1,0,0,4,0,8,0,6,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step189877 : Forces 13 101 12 [1,9,0,4,0,8,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277589 : Forces 13 101 13 [1,9,11,4,0,8,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277590 : Forces 13 101 13 [1,9,11,4,12,8,0,6,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step277591 : Forces 13 101 13 [1,9,11,4,0,8,12,6,7,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step277592 : Forces 13 101 13 [1,9,11,4,0,8,0,6,7,12,2,3] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step189878 : Forces 13 101 12 [1,9,11,4,0,8,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step277589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277590⟩, True.intro⟩, step277591⟩, True.intro⟩, True.intro⟩, step277592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189879 : Forces 13 101 12 [1,9,0,4,11,8,0,6,7,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step277593 : Forces 13 101 13 [1,9,0,4,0,8,11,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277594 : Forces 13 101 13 [1,9,12,4,0,8,11,6,7,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step277595 : Forces 13 101 13 [1,9,0,4,12,8,11,6,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step277596 : Forces 13 101 13 [1,9,0,4,0,8,11,6,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189880 : Forces 13 101 12 [1,9,0,4,0,8,11,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step277593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277594⟩, True.intro⟩, step277595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189881 : Forces 13 101 12 [1,9,0,4,0,8,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119374 : Forces 13 101 11 [1,9,0,4,0,8,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step189877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189878⟩, True.intro⟩, step189879⟩, True.intro⟩, step189880⟩, True.intro⟩, True.intro⟩, step189881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64850 : Forces 13 101 10 [1,9,0,4,0,8,0,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119374
  decide +kernel

theorem step64851 : Forces 13 101 10 [1,0,9,4,0,8,0,6,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step64852 : Forces 13 101 10 [1,0,0,4,9,8,0,6,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step64853 : Forces 13 101 10 [1,0,0,4,0,8,9,6,7,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64854 : Forces 13 101 10 [1,0,0,4,0,8,0,6,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step30621 : Forces 13 101 9 [1,0,0,4,0,8,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step64849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64850⟩, step64851⟩, True.intro⟩, step64852⟩, True.intro⟩, step64853⟩, True.intro⟩, True.intro⟩, step64854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64855 : Forces 13 101 10 [1,0,0,4,0,0,8,6,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step189882 : Forces 13 101 12 [1,9,0,4,0,0,8,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189883 : Forces 13 101 12 [1,9,11,4,0,0,8,6,7,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step189884 : Forces 13 101 12 [1,9,0,4,11,0,8,6,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step189885 : Forces 13 101 12 [1,9,0,4,0,11,8,6,7,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x64c5246290314722414834518828c2)] ?_
  decide +kernel

theorem step189886 : Forces 13 101 12 [1,9,0,4,0,0,8,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step119375 : Forces 13 101 11 [1,9,0,4,0,0,8,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step189882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189883⟩, True.intro⟩, step189884⟩, step189885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64856 : Forces 13 101 10 [1,9,0,4,0,0,8,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119375
  decide +kernel

theorem step64857 : Forces 13 101 10 [1,0,9,4,0,0,8,6,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step64858 : Forces 13 101 10 [1,0,0,4,9,0,8,6,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step64859 : Forces 13 101 10 [1,0,0,4,0,9,8,6,7,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64860 : Forces 13 101 10 [1,0,0,4,0,0,8,6,7,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30622 : Forces 13 101 9 [1,0,0,4,0,0,8,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step64855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64856⟩, step64857⟩, True.intro⟩, step64858⟩, step64859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30623 : Forces 13 101 9 [1,0,0,4,0,0,0,6,7,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step14028 : Forces 13 101 8 [1,0,0,4,0,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step30617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30618⟩, step30619⟩, True.intro⟩, step30620⟩, step30621⟩, step30622⟩, True.intro⟩, True.intro⟩, step30623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30624 : Forces 13 101 9 [1,0,0,4,0,0,0,6,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step30625 : Forces 13 101 9 [1,8,0,4,0,0,0,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step30626 : Forces 13 101 9 [1,0,8,4,0,0,0,6,0,7,2,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step30627 : Forces 13 101 9 [1,0,0,4,8,0,0,6,0,7,2,3] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step119376 : Forces 13 101 11 [1,0,0,4,0,8,0,6,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step119377 : Forces 13 101 11 [1,10,0,4,0,8,0,6,0,7,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98941320e61e31482c418820c2),(2,p 0xe738529418c6),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step119378 : Forces 13 101 11 [1,0,10,4,0,8,0,6,0,7,2,3] [] Required := by
  refine priced 10001 [(556,p 0xc98941320e622394818a3122082),(555,p 0xc98941320e61e314814a3122082),(1667,p 0x39ce14a50a1082)] ?_
  decide +kernel

theorem step119379 : Forces 13 101 11 [1,0,0,4,10,8,0,6,0,7,2,3] [] Required := by
  refine priced 9998 [(294,p 0xc98941320e61072883906962882),(588,p 0xc98941320e61072873906922082),(294,p 0x4a5244739848a1082),(1765,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step189887 : Forces 13 101 12 [1,0,0,4,0,8,10,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step189888 : Forces 13 101 12 [1,11,0,4,0,8,10,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step189889 : Forces 13 101 12 [1,0,11,4,0,8,10,6,0,7,2,3] [] Required := by
  refine priced 9998 [(833,p 0x32625025271e394818a3122082),(417,p 0x12948d14a40a1082),(2083,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step189890 : Forces 13 101 12 [1,0,0,4,11,8,10,6,0,7,2,3] [] Required := by
  refine priced 9998 [(714,p 0x1931281693894986922082),(1429,p 0x94a448a1082),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step189891 : Forces 13 101 12 [1,0,0,4,0,8,10,6,11,7,2,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step119380 : Forces 13 101 11 [1,0,0,4,0,8,10,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step189887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step189888⟩, step189889⟩, True.intro⟩, step189890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119381 : Forces 13 101 11 [1,0,0,4,0,8,0,6,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step64861 : Forces 13 101 10 [1,0,0,4,0,8,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step119376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119377⟩, step119378⟩, True.intro⟩, step119379⟩, True.intro⟩, step119380⟩, True.intro⟩, step119381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30628 : Forces 13 101 9 [1,0,0,4,0,8,0,6,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step64861
  decide +kernel

theorem step30629 : Forces 13 101 9 [1,0,0,4,0,0,8,6,0,7,2,3] [] Required := by
  refine priced 40 [(2,p 0x1931281893934482905922082),(6,p 0x12948f2c529048a1082),(2,p 0x12948d2c529048a1082),(5,p 0x4a5234529448a1082),(1,p 0x12948d14a50a1082)] ?_
  decide +kernel

theorem step30630 : Forces 13 101 9 [1,0,0,4,0,0,0,6,8,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step14029 : Forces 13 101 8 [1,0,0,4,0,0,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step30624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30625⟩, step30626⟩, True.intro⟩, step30627⟩, step30628⟩, step30629⟩, True.intro⟩, step30630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14030 : Forces 13 101 8 [1,0,0,4,0,0,0,0,6,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
