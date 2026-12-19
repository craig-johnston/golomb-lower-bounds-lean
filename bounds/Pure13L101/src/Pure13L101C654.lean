import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30574 : Forces 13 101 9 [1,0,0,4,0,0,6,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step119265 : Forces 13 101 11 [1,8,0,4,0,0,6,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step119266 : Forces 13 101 11 [1,8,10,4,0,0,6,7,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step189644 : Forces 13 101 12 [1,8,0,4,10,0,6,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step277332 : Forces 13 101 13 [1,8,11,4,10,0,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step277333 : Forces 13 101 13 [1,8,11,4,10,12,6,7,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step277334 : Forces 13 101 13 [1,8,11,4,10,0,6,7,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step277335 : Forces 13 101 13 [1,8,11,4,10,0,6,7,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189645 : Forces 13 101 12 [1,8,11,4,10,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step277332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277333⟩, True.intro⟩, True.intro⟩, step277334⟩, step277335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277336 : Forces 13 101 13 [1,8,0,4,10,11,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277337 : Forces 13 101 13 [1,8,12,4,10,11,6,7,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step277338 : Forces 13 101 13 [1,8,0,4,10,11,6,7,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step277339 : Forces 13 101 13 [1,8,0,4,10,11,6,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189646 : Forces 13 101 12 [1,8,0,4,10,11,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step277336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277338⟩, step277339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277340 : Forces 13 101 13 [1,8,0,4,10,0,6,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277341 : Forces 13 101 13 [1,8,12,4,10,0,6,7,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step277342 : Forces 13 101 13 [1,8,0,4,10,12,6,7,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step277343 : Forces 13 101 13 [1,8,0,4,10,0,6,7,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189647 : Forces 13 101 12 [1,8,0,4,10,0,6,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step277340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277341⟩, True.intro⟩, True.intro⟩, step277342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189648 : Forces 13 101 12 [1,8,0,4,10,0,6,7,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119267 : Forces 13 101 11 [1,8,0,4,10,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step189644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189645⟩, True.intro⟩, True.intro⟩, step189646⟩, True.intro⟩, True.intro⟩, step189647⟩, step189648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189649 : Forces 13 101 12 [1,8,0,4,0,10,6,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189650 : Forces 13 101 12 [1,8,11,4,0,10,6,7,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step277344 : Forces 13 101 13 [1,8,0,4,11,10,6,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277345 : Forces 13 101 13 [1,8,12,4,11,10,6,7,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277346 : Forces 13 101 13 [1,8,0,4,11,10,6,7,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step277347 : Forces 13 101 13 [1,8,0,4,11,10,6,7,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step189651 : Forces 13 101 12 [1,8,0,4,11,10,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step277344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277346⟩, step277347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277348 : Forces 13 101 13 [1,8,0,4,0,10,6,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277349 : Forces 13 101 13 [1,8,12,4,0,10,6,7,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step277350 : Forces 13 101 13 [1,8,0,4,12,10,6,7,11,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277351 : Forces 13 101 13 [1,8,0,4,0,10,6,7,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step189652 : Forces 13 101 12 [1,8,0,4,0,10,6,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step277348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277349⟩, True.intro⟩, step277350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189653 : Forces 13 101 12 [1,8,0,4,0,10,6,7,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119268 : Forces 13 101 11 [1,8,0,4,0,10,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step189649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189650⟩, True.intro⟩, step189651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189652⟩, step189653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189654 : Forces 13 101 12 [1,8,0,4,0,0,6,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189655 : Forces 13 101 12 [1,8,11,4,0,0,6,7,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step277352 : Forces 13 101 13 [1,8,0,4,11,0,6,7,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step410656 : Forces 13 101 15 [1,8,12,4,11,0,6,7,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step410657 : Forces 13 101 15 [1,8,12,4,11,14,6,7,10,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step410658 : Forces 13 101 15 [1,8,12,4,11,0,6,7,10,14,2,3] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step362160 : Forces 13 101 14 [1,8,12,4,11,0,6,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step410656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277353 : Forces 13 101 13 [1,8,12,4,11,0,6,7,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step362160
  decide +kernel

theorem step277354 : Forces 13 101 13 [1,8,0,4,11,12,6,7,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step277355 : Forces 13 101 13 [1,8,0,4,11,0,6,7,10,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189656 : Forces 13 101 12 [1,8,0,4,11,0,6,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step277352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277353⟩, True.intro⟩, True.intro⟩, step277354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189657 : Forces 13 101 12 [1,8,0,4,0,11,6,7,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189658 : Forces 13 101 12 [1,8,0,4,0,0,6,7,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119269 : Forces 13 101 11 [1,8,0,4,0,0,6,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step189654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189655⟩, True.intro⟩, step189656⟩, step189657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189659 : Forces 13 101 12 [1,8,0,4,0,0,6,7,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step189660 : Forces 13 101 12 [1,8,11,4,0,0,6,7,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189661 : Forces 13 101 12 [1,8,0,4,11,0,6,7,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step410659 : Forces 13 101 15 [1,8,0,4,0,11,6,7,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step410660 : Forces 13 101 15 [1,8,14,4,0,11,6,7,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step410661 : Forces 13 101 15 [1,8,0,4,14,11,6,7,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step410662 : Forces 13 101 15 [1,8,0,4,0,11,6,7,14,10,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step362161 : Forces 13 101 14 [1,8,0,4,0,11,6,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step410659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410660⟩, True.intro⟩, step410661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277356 : Forces 13 101 13 [1,8,0,4,0,11,6,7,0,10,2,3] [] Required := by
  refine advance 6 8 ?_ step362161
  decide +kernel

theorem step189662 : Forces 13 101 12 [1,8,0,4,0,11,6,7,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277356
  decide +kernel

theorem step189663 : Forces 13 101 12 [1,8,0,4,0,0,6,7,11,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step119270 : Forces 13 101 11 [1,8,0,4,0,0,6,7,0,10,2,3] [] Required := by
  refine splitGap ?_ step189659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189660⟩, True.intro⟩, step189661⟩, step189662⟩, True.intro⟩, True.intro⟩, step189663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64753 : Forces 13 101 10 [1,8,0,4,0,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119266⟩, True.intro⟩, step119267⟩, step119268⟩, True.intro⟩, True.intro⟩, step119269⟩, step119270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30575 : Forces 13 101 9 [1,8,0,4,0,0,6,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64753
  decide +kernel

theorem step64754 : Forces 13 101 10 [1,0,8,4,0,0,6,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64755 : Forces 13 101 10 [1,9,8,4,0,0,6,7,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x32992940949c89a2948),(1666,p 0x194c94a07962948),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step64756 : Forces 13 101 10 [1,0,8,4,9,0,6,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step119271 : Forces 13 101 11 [1,0,8,4,0,9,6,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step119272 : Forces 13 101 11 [1,10,8,4,0,9,6,7,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step119273 : Forces 13 101 11 [1,0,8,4,10,9,6,7,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step119274 : Forces 13 101 11 [1,0,8,4,0,9,6,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119275 : Forces 13 101 11 [1,0,8,4,0,9,6,7,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64757 : Forces 13 101 10 [1,0,8,4,0,9,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step119271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119272⟩, True.intro⟩, True.intro⟩, step119273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119274⟩, step119275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64758 : Forces 13 101 10 [1,0,8,4,0,0,6,7,9,0,2,3] [] Required := by
  refine priced 10000 [(545,p 0x19314918a40c51c9a241481ca3162882),(182,p 0x64b52489a294814a3122082),(455,p 0x64a52489a294814a3122082),(182,p 0x32529244b14a4122082),(363,p 0x18c60a1082)] ?_
  decide +kernel

theorem step64759 : Forces 13 101 10 [1,0,8,4,0,0,6,7,0,9,2,3] [] Required := by
  refine priced 10001 [(508,p 0xc98940c49c9a241481ca3162882),(429,p 0xc94940949c89a294814a3122082),(391,p 0x4a523cb14a40e1882),(508,p 0xf14a50a1082),(391,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step30576 : Forces 13 101 9 [1,0,8,4,0,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64755⟩, True.intro⟩, True.intro⟩, step64756⟩, step64757⟩, True.intro⟩, True.intro⟩, step64758⟩, step64759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30577 : Forces 13 101 9 [1,0,0,4,8,0,6,7,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step64760 : Forces 13 101 10 [1,0,0,4,0,8,6,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step189664 : Forces 13 101 12 [1,9,0,4,0,8,6,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189665 : Forces 13 101 12 [1,9,11,4,0,8,6,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step189666 : Forces 13 101 12 [1,9,0,4,11,8,6,7,0,0,2,3] [] Required := by
  refine priced 9999 [(690,p 0x32c98940a49c4a4c34518828c2),(344,p 0x196494a04a4e2c418820c2),(345,p 0x6494a420c6)] ?_
  decide +kernel

theorem step277357 : Forces 13 101 13 [1,9,0,4,0,8,6,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277358 : Forces 13 101 13 [1,9,12,4,0,8,6,7,11,0,2,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step277359 : Forces 13 101 13 [1,9,0,4,12,8,6,7,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step277360 : Forces 13 101 13 [1,9,0,4,0,8,6,7,11,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step189667 : Forces 13 101 12 [1,9,0,4,0,8,6,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step277357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277358⟩, True.intro⟩, step277359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189668 : Forces 13 101 12 [1,9,0,4,0,8,6,7,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119276 : Forces 13 101 11 [1,9,0,4,0,8,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step189664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189665⟩, True.intro⟩, step189666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189667⟩, step189668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64761 : Forces 13 101 10 [1,9,0,4,0,8,6,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119276
  decide +kernel

theorem step64762 : Forces 13 101 10 [1,0,9,4,0,8,6,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64763 : Forces 13 101 10 [1,0,0,4,9,8,6,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step64764 : Forces 13 101 10 [1,0,0,4,0,8,6,7,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64765 : Forces 13 101 10 [1,0,0,4,0,8,6,7,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30578 : Forces 13 101 9 [1,0,0,4,0,8,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step64760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64761⟩, step64762⟩, True.intro⟩, step64763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64764⟩, step64765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64766 : Forces 13 101 10 [1,0,0,4,0,0,6,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step189669 : Forces 13 101 12 [1,9,0,4,0,0,6,7,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189670 : Forces 13 101 12 [1,9,11,4,0,0,6,7,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189671 : Forces 13 101 12 [1,9,0,4,11,0,6,7,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277361 : Forces 13 101 13 [1,9,0,4,0,11,6,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277362 : Forces 13 101 13 [1,9,12,4,0,11,6,7,8,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step277363 : Forces 13 101 13 [1,9,0,4,12,11,6,7,8,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c5205a8e34518828c2),(86,p 0x64c5245a902c518828c2),(86,p 0x3262922c518828c2)] ?_
  decide +kernel

theorem step277364 : Forces 13 101 13 [1,9,0,4,0,11,6,7,8,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189672 : Forces 13 101 12 [1,9,0,4,0,11,6,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step277361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277362⟩, True.intro⟩, step277363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189673 : Forces 13 101 12 [1,9,0,4,0,0,6,7,8,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step119277 : Forces 13 101 11 [1,9,0,4,0,0,6,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step189669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189670⟩, True.intro⟩, step189671⟩, step189672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64767 : Forces 13 101 10 [1,9,0,4,0,0,6,7,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119277
  decide +kernel

theorem step64768 : Forces 13 101 10 [1,0,9,4,0,0,6,7,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64769 : Forces 13 101 10 [1,0,0,4,9,0,6,7,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step64770 : Forces 13 101 10 [1,0,0,4,0,9,6,7,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64771 : Forces 13 101 10 [1,0,0,4,0,0,6,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x134472905962882),(1,p 0x113c62904922082),(1,p 0xf34529038e1882)] ?_
  decide +kernel

theorem step30579 : Forces 13 101 9 [1,0,0,4,0,0,6,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step64766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64767⟩, step64768⟩, True.intro⟩, step64769⟩, step64770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30580 : Forces 13 101 9 [1,0,0,4,0,0,6,7,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step14019 : Forces 13 101 8 [1,0,0,4,0,0,6,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30575⟩, step30576⟩, True.intro⟩, step30577⟩, step30578⟩, True.intro⟩, True.intro⟩, step30579⟩, step30580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30581 : Forces 13 101 9 [1,0,0,4,0,0,6,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step119278 : Forces 13 101 11 [1,8,0,4,0,0,6,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step189674 : Forces 13 101 12 [1,8,10,4,0,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step189675 : Forces 13 101 12 [1,8,10,4,11,0,6,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step189676 : Forces 13 101 12 [1,8,10,4,0,11,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c3c62902946),(1666,p 0x4210)] ?_
  decide +kernel

theorem step189677 : Forces 13 101 12 [1,8,10,4,0,0,6,11,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step189678 : Forces 13 101 12 [1,8,10,4,0,0,6,0,7,11,2,3] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step119279 : Forces 13 101 11 [1,8,10,4,0,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step189674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189675⟩, step189676⟩, True.intro⟩, step189677⟩, True.intro⟩, step189678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189679 : Forces 13 101 12 [1,8,0,4,10,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189680 : Forces 13 101 12 [1,8,11,4,10,0,6,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277365 : Forces 13 101 13 [1,8,0,4,10,11,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277366 : Forces 13 101 13 [1,8,12,4,10,11,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step277367 : Forces 13 101 13 [1,8,0,4,10,11,6,12,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step277368 : Forces 13 101 13 [1,8,0,4,10,11,6,0,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189681 : Forces 13 101 12 [1,8,0,4,10,11,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step277365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277367⟩, True.intro⟩, step277368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277369 : Forces 13 101 13 [1,8,0,4,10,0,6,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277370 : Forces 13 101 13 [1,8,12,4,10,0,6,11,7,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step277371 : Forces 13 101 13 [1,8,0,4,10,12,6,11,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step277372 : Forces 13 101 13 [1,8,0,4,10,0,6,11,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189682 : Forces 13 101 12 [1,8,0,4,10,0,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step277369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277370⟩, True.intro⟩, True.intro⟩, step277371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189683 : Forces 13 101 12 [1,8,0,4,10,0,6,0,7,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step119280 : Forces 13 101 11 [1,8,0,4,10,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step189679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189680⟩, True.intro⟩, True.intro⟩, step189681⟩, True.intro⟩, step189682⟩, True.intro⟩, step189683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189684 : Forces 13 101 12 [1,8,0,4,0,10,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277373 : Forces 13 101 13 [1,8,11,4,0,10,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277374 : Forces 13 101 13 [1,8,11,4,12,10,6,0,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277375 : Forces 13 101 13 [1,8,11,4,0,10,6,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step277376 : Forces 13 101 13 [1,8,11,4,0,10,6,0,7,12,2,3] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step189685 : Forces 13 101 12 [1,8,11,4,0,10,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step277373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277374⟩, True.intro⟩, True.intro⟩, step277375⟩, True.intro⟩, step277376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277377 : Forces 13 101 13 [1,8,0,4,11,10,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277378 : Forces 13 101 13 [1,8,12,4,11,10,6,0,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step277379 : Forces 13 101 13 [1,8,0,4,11,10,6,12,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step277380 : Forces 13 101 13 [1,8,0,4,11,10,6,0,7,12,2,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step189686 : Forces 13 101 12 [1,8,0,4,11,10,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step277377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277379⟩, True.intro⟩, step277380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277381 : Forces 13 101 13 [1,8,0,4,0,10,6,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277382 : Forces 13 101 13 [1,8,12,4,0,10,6,11,7,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step277383 : Forces 13 101 13 [1,8,0,4,12,10,6,11,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step277384 : Forces 13 101 13 [1,8,0,4,0,10,6,11,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189687 : Forces 13 101 12 [1,8,0,4,0,10,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step277381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277382⟩, True.intro⟩, step277383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189688 : Forces 13 101 12 [1,8,0,4,0,10,6,0,7,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119281 : Forces 13 101 11 [1,8,0,4,0,10,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step189684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189685⟩, True.intro⟩, step189686⟩, True.intro⟩, True.intro⟩, step189687⟩, True.intro⟩, step189688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189689 : Forces 13 101 12 [1,8,0,4,0,0,6,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189690 : Forces 13 101 12 [1,8,11,4,0,0,6,10,7,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step277385 : Forces 13 101 13 [1,8,0,4,11,0,6,10,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277386 : Forces 13 101 13 [1,8,12,4,11,0,6,10,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277387 : Forces 13 101 13 [1,8,0,4,11,12,6,10,7,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step277388 : Forces 13 101 13 [1,8,0,4,11,0,6,10,7,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189691 : Forces 13 101 12 [1,8,0,4,11,0,6,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step277385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277386⟩, True.intro⟩, True.intro⟩, step277387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189692 : Forces 13 101 12 [1,8,0,4,0,11,6,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189693 : Forces 13 101 12 [1,8,0,4,0,0,6,10,7,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119282 : Forces 13 101 11 [1,8,0,4,0,0,6,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step189689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189690⟩, True.intro⟩, step189691⟩, step189692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119283 : Forces 13 101 11 [1,8,0,4,0,0,6,0,7,10,2,3] [] Required := by
  refine priced 7 [(1,p 0x5c941c89e39482c418820c2)] ?_
  decide +kernel

theorem step64772 : Forces 13 101 10 [1,8,0,4,0,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119279⟩, True.intro⟩, step119280⟩, step119281⟩, True.intro⟩, step119282⟩, True.intro⟩, step119283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30582 : Forces 13 101 9 [1,8,0,4,0,0,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64772
  decide +kernel

theorem step30583 : Forces 13 101 9 [1,0,8,4,0,0,6,0,7,0,2,3] [] Required := by
  refine priced 10000 [(263,p 0x32629264b41c9a239481ca3162882),(263,p 0x3262924c941c99e314814a3122082),(263,p 0x3262924c941c89e314814a3122082),(527,p 0x325a924c941c89a314814a3122082),(263,p 0x325a924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step64773 : Forces 13 101 10 [1,0,0,4,8,0,6,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step189694 : Forces 13 101 12 [1,9,0,4,8,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189695 : Forces 13 101 12 [1,9,11,4,8,0,6,0,7,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99262873103986),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step189696 : Forces 13 101 12 [1,9,0,4,8,11,6,0,7,0,2,3] [] Required := by
  refine priced 10000 [(328,p 0xc98a499310712830941442083c518828c2),(164,p 0x32629254941c420c2c418820c2),(656,p 0x3262924c941c420c2c418820c2),(163,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step189697 : Forces 13 101 12 [1,9,0,4,8,0,6,11,7,0,2,3] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520628e4c931441883c518828c2),(257,p 0xc98a48c5205a8e4c8314398834518828c2),(513,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step189698 : Forces 13 101 12 [1,9,0,4,8,0,6,0,7,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step119284 : Forces 13 101 11 [1,9,0,4,8,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step189694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189695⟩, True.intro⟩, True.intro⟩, step189696⟩, True.intro⟩, step189697⟩, True.intro⟩, step189698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64774 : Forces 13 101 10 [1,9,0,4,8,0,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119284
  decide +kernel

theorem step64775 : Forces 13 101 10 [1,0,9,4,8,0,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step64776 : Forces 13 101 10 [1,0,0,4,8,9,6,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step64777 : Forces 13 101 10 [1,0,0,4,8,0,6,9,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step64778 : Forces 13 101 10 [1,0,0,4,8,0,6,0,7,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x5c941c88e62873105922082)] ?_
  decide +kernel

theorem step30584 : Forces 13 101 9 [1,0,0,4,8,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step64773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64774⟩, step64775⟩, True.intro⟩, True.intro⟩, step64776⟩, True.intro⟩, step64777⟩, True.intro⟩, step64778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30585 : Forces 13 101 9 [1,0,0,4,0,8,6,0,7,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step64779 : Forces 13 101 10 [1,0,0,4,0,0,6,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step189699 : Forces 13 101 12 [1,9,0,4,0,0,6,8,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189700 : Forces 13 101 12 [1,9,11,4,0,0,6,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189701 : Forces 13 101 12 [1,9,0,4,11,0,6,8,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277389 : Forces 13 101 13 [1,9,0,4,0,11,6,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277390 : Forces 13 101 13 [1,9,12,4,0,11,6,8,7,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step277391 : Forces 13 101 13 [1,9,0,4,12,11,6,8,7,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c5205a8e34518828c2),(86,p 0x64c5245a902c518828c2),(86,p 0x3262922c518828c2)] ?_
  decide +kernel

theorem step277392 : Forces 13 101 13 [1,9,0,4,0,11,6,8,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189702 : Forces 13 101 12 [1,9,0,4,0,11,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step277389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277390⟩, True.intro⟩, step277391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189703 : Forces 13 101 12 [1,9,0,4,0,0,6,8,7,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step119285 : Forces 13 101 11 [1,9,0,4,0,0,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step189699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189700⟩, True.intro⟩, step189701⟩, step189702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64780 : Forces 13 101 10 [1,9,0,4,0,0,6,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119285
  decide +kernel

theorem step119286 : Forces 13 101 11 [1,0,9,4,0,0,6,8,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step277393 : Forces 13 101 13 [1,10,9,4,0,0,6,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step277394 : Forces 13 101 13 [1,10,9,4,12,0,6,8,7,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x19314918a40b51c99062883103186),(86,p 0x64c5245a904473143988),(86,p 0x3262924473143988)] ?_
  decide +kernel

theorem step445559 : Forces 13 101 17 [1,10,9,4,0,12,6,8,7,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step445560 : Forces 13 101 17 [1,10,9,4,16,12,6,8,7,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step445561 : Forces 13 101 17 [1,10,9,4,0,12,6,8,7,16,2,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step435160 : Forces 13 101 16 [1,10,9,4,0,12,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step445559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410663 : Forces 13 101 15 [1,10,9,4,0,12,6,8,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step435160
  decide +kernel

theorem step362162 : Forces 13 101 14 [1,10,9,4,0,12,6,8,7,0,2,3] [] Required := by
  refine advance 6 8 ?_ step410663
  decide +kernel

theorem step277395 : Forces 13 101 13 [1,10,9,4,0,12,6,8,7,0,2,3] [] Required := by
  refine advance 2 4 ?_ step362162
  decide +kernel

theorem step277396 : Forces 13 101 13 [1,10,9,4,0,0,6,8,7,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step189704 : Forces 13 101 12 [1,10,9,4,0,0,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step277393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277394⟩, step277395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119287 : Forces 13 101 11 [1,10,9,4,0,0,6,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step189704
  decide +kernel

theorem step119288 : Forces 13 101 11 [1,0,9,4,10,0,6,8,7,0,2,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step119289 : Forces 13 101 11 [1,0,9,4,0,10,6,8,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step119290 : Forces 13 101 11 [1,0,9,4,0,0,6,8,7,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64781 : Forces 13 101 10 [1,0,9,4,0,0,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step119286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119287⟩, True.intro⟩, True.intro⟩, step119288⟩, step119289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64782 : Forces 13 101 10 [1,0,0,4,9,0,6,8,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step64783 : Forces 13 101 10 [1,0,0,4,0,9,6,8,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64784 : Forces 13 101 10 [1,0,0,4,0,0,6,8,7,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30586 : Forces 13 101 9 [1,0,0,4,0,0,6,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step64779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64780⟩, step64781⟩, True.intro⟩, step64782⟩, step64783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30587 : Forces 13 101 9 [1,0,0,4,0,0,6,0,7,8,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14020 : Forces 13 101 8 [1,0,0,4,0,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30582⟩, step30583⟩, True.intro⟩, step30584⟩, step30585⟩, True.intro⟩, step30586⟩, True.intro⟩, step30587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30588 : Forces 13 101 9 [1,0,0,4,0,0,6,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step30589 : Forces 13 101 9 [1,8,0,4,0,0,6,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step30590 : Forces 13 101 9 [1,0,8,4,0,0,6,0,0,7,2,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step30591 : Forces 13 101 9 [1,0,0,4,8,0,6,0,0,7,2,3] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step30592 : Forces 13 101 9 [1,0,0,4,0,8,6,0,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0x195c941c420c3c72905922082),(1,p 0x9a2420e2c529048a1082),(1,p 0x990840529438a1082)] ?_
  decide +kernel

theorem step30593 : Forces 13 101 9 [1,0,0,4,0,0,6,8,0,7,2,3] [] Required := by
  refine priced 40 [(2,p 0x1931281893934482905922082),(6,p 0x12948f2c529048a1082),(2,p 0x12948d2c529048a1082),(5,p 0x4a5234529448a1082),(1,p 0x12948d14a50a1082)] ?_
  decide +kernel

theorem step30594 : Forces 13 101 9 [1,0,0,4,0,0,6,0,8,7,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14021 : Forces 13 101 8 [1,0,0,4,0,0,6,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30589⟩, step30590⟩, True.intro⟩, step30591⟩, step30592⟩, True.intro⟩, step30593⟩, step30594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14022 : Forces 13 101 8 [1,0,0,4,0,0,0,6,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step64785 : Forces 13 101 10 [1,7,0,4,0,0,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step64786 : Forces 13 101 10 [1,7,9,4,0,0,0,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

end Pure13L101
