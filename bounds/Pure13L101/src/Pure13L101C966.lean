import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33396 : Forces 13 101 9 [1,3,0,6,0,0,0,0,7,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step33397 : Forces 13 101 9 [1,3,8,6,0,0,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step71753 : Forces 13 101 10 [1,3,0,6,8,0,0,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step71754 : Forces 13 101 10 [1,3,9,6,8,0,0,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130148 : Forces 13 101 11 [1,3,0,6,8,9,0,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130149 : Forces 13 101 11 [1,3,10,6,8,9,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step205232 : Forces 13 101 12 [1,3,0,6,8,9,10,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205233 : Forces 13 101 12 [1,3,11,6,8,9,10,0,7,5,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step205234 : Forces 13 101 12 [1,3,0,6,8,9,10,11,7,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step205235 : Forces 13 101 12 [1,3,0,6,8,9,10,0,7,5,11,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step130150 : Forces 13 101 11 [1,3,0,6,8,9,10,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205234⟩, True.intro⟩, True.intro⟩, step205235⟩, True.intro⟩
  decide +kernel

theorem step130151 : Forces 13 101 11 [1,3,0,6,8,9,0,10,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step130152 : Forces 13 101 11 [1,3,0,6,8,9,0,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71755 : Forces 13 101 10 [1,3,0,6,8,9,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130150⟩, step130151⟩, True.intro⟩, True.intro⟩, step130152⟩, True.intro⟩
  decide +kernel

theorem step130153 : Forces 13 101 11 [1,3,0,6,8,0,9,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130154 : Forces 13 101 11 [1,3,10,6,8,0,9,0,7,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step205236 : Forces 13 101 12 [1,3,0,6,8,10,9,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205237 : Forces 13 101 12 [1,3,11,6,8,10,9,0,7,5,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step205238 : Forces 13 101 12 [1,3,0,6,8,10,9,11,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step205239 : Forces 13 101 12 [1,3,0,6,8,10,9,0,7,5,11,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step130155 : Forces 13 101 11 [1,3,0,6,8,10,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205238⟩, True.intro⟩, True.intro⟩, step205239⟩, True.intro⟩
  decide +kernel

theorem step130156 : Forces 13 101 11 [1,3,0,6,8,0,9,10,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130157 : Forces 13 101 11 [1,3,0,6,8,0,9,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71756 : Forces 13 101 10 [1,3,0,6,8,0,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130154⟩, True.intro⟩, True.intro⟩, step130155⟩, True.intro⟩, step130156⟩, True.intro⟩, True.intro⟩, step130157⟩, True.intro⟩
  decide +kernel

theorem step71757 : Forces 13 101 10 [1,3,0,6,8,0,0,9,7,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41544831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71758 : Forces 13 101 10 [1,3,0,6,8,0,0,0,7,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33398 : Forces 13 101 9 [1,3,0,6,8,0,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step71753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71754⟩, True.intro⟩, True.intro⟩, step71755⟩, step71756⟩, step71757⟩, True.intro⟩, True.intro⟩, step71758⟩, True.intro⟩
  decide +kernel

theorem step71759 : Forces 13 101 10 [1,3,0,6,0,8,0,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71760 : Forces 13 101 10 [1,3,9,6,0,8,0,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130158 : Forces 13 101 11 [1,3,0,6,9,8,0,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130159 : Forces 13 101 11 [1,3,10,6,9,8,0,0,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step205240 : Forces 13 101 12 [1,3,0,6,9,8,10,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205241 : Forces 13 101 12 [1,3,11,6,9,8,10,0,7,5,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step205242 : Forces 13 101 12 [1,3,0,6,9,8,10,11,7,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step205243 : Forces 13 101 12 [1,3,0,6,9,8,10,0,7,5,11,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step130160 : Forces 13 101 11 [1,3,0,6,9,8,10,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205242⟩, True.intro⟩, True.intro⟩, step205243⟩, True.intro⟩
  decide +kernel

theorem step130161 : Forces 13 101 11 [1,3,0,6,9,8,0,10,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step130162 : Forces 13 101 11 [1,3,0,6,9,8,0,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71761 : Forces 13 101 10 [1,3,0,6,9,8,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130160⟩, step130161⟩, True.intro⟩, True.intro⟩, step130162⟩, True.intro⟩
  decide +kernel

theorem step71762 : Forces 13 101 10 [1,3,0,6,0,8,9,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71763 : Forces 13 101 10 [1,3,0,6,0,8,0,9,7,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step71764 : Forces 13 101 10 [1,3,0,6,0,8,0,0,7,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x55320e61e314824418820c2),(1,p 0x5511ce61a314824318818c2),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step33399 : Forces 13 101 9 [1,3,0,6,0,8,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step71759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71760⟩, True.intro⟩, step71761⟩, True.intro⟩, step71762⟩, step71763⟩, True.intro⟩, True.intro⟩, step71764⟩, True.intro⟩
  decide +kernel

theorem step71765 : Forces 13 101 10 [1,3,0,6,0,0,8,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71766 : Forces 13 101 10 [1,3,9,6,0,0,8,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130163 : Forces 13 101 11 [1,3,0,6,9,0,8,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130164 : Forces 13 101 11 [1,3,10,6,9,0,8,0,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step205244 : Forces 13 101 12 [1,3,0,6,9,10,8,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205245 : Forces 13 101 12 [1,3,11,6,9,10,8,0,7,5,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step205246 : Forces 13 101 12 [1,3,0,6,9,10,8,11,7,5,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step205247 : Forces 13 101 12 [1,3,0,6,9,10,8,0,7,5,11,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step130165 : Forces 13 101 11 [1,3,0,6,9,10,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205246⟩, True.intro⟩, True.intro⟩, step205247⟩, True.intro⟩
  decide +kernel

theorem step130166 : Forces 13 101 11 [1,3,0,6,9,0,8,10,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130167 : Forces 13 101 11 [1,3,0,6,9,0,8,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71767 : Forces 13 101 10 [1,3,0,6,9,0,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130164⟩, True.intro⟩, True.intro⟩, step130165⟩, True.intro⟩, step130166⟩, True.intro⟩, True.intro⟩, step130167⟩, True.intro⟩
  decide +kernel

theorem step71768 : Forces 13 101 10 [1,3,0,6,0,9,8,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71769 : Forces 13 101 10 [1,3,0,6,0,0,8,9,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step71770 : Forces 13 101 10 [1,3,0,6,0,0,8,0,7,5,9,2] [] Required := by
  refine priced 10000 [(526,p 0x64a41c89e39482c418820c2),(1053,p 0x54941c79e314824418820c2),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step33400 : Forces 13 101 9 [1,3,0,6,0,0,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step71765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71766⟩, True.intro⟩, step71767⟩, step71768⟩, True.intro⟩, step71769⟩, True.intro⟩, True.intro⟩, step71770⟩, True.intro⟩
  decide +kernel

theorem step33401 : Forces 13 101 9 [1,3,0,6,0,0,0,8,7,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step33402 : Forces 13 101 9 [1,3,0,6,0,0,0,0,7,5,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14713 : Forces 13 101 8 [1,3,0,6,0,0,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step33396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33397⟩, True.intro⟩, step33398⟩, step33399⟩, step33400⟩, step33401⟩, True.intro⟩, True.intro⟩, step33402⟩, True.intro⟩
  decide +kernel

theorem step33403 : Forces 13 101 9 [1,3,0,6,0,0,0,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step33404 : Forces 13 101 9 [1,3,8,6,0,0,0,0,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step33405 : Forces 13 101 9 [1,3,0,6,8,0,0,0,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step130168 : Forces 13 101 11 [1,3,0,6,0,8,0,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130169 : Forces 13 101 11 [1,3,10,6,0,8,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205248 : Forces 13 101 12 [1,3,0,6,10,8,0,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step205249 : Forces 13 101 12 [1,3,11,6,10,8,0,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373579 : Forces 13 101 14 [1,3,0,6,10,8,11,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373580 : Forces 13 101 14 [1,3,13,6,10,8,11,0,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step373581 : Forces 13 101 14 [1,3,0,6,10,8,11,13,0,5,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step373582 : Forces 13 101 14 [1,3,0,6,10,8,11,0,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step296387 : Forces 13 101 13 [1,3,0,6,10,8,11,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373581⟩, step373582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205250 : Forces 13 101 12 [1,3,0,6,10,8,11,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296387
  decide +kernel

theorem step373583 : Forces 13 101 14 [1,3,0,6,10,8,0,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373584 : Forces 13 101 14 [1,3,13,6,10,8,0,11,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step373585 : Forces 13 101 14 [1,3,0,6,10,8,13,11,0,5,7,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step373586 : Forces 13 101 14 [1,3,0,6,10,8,0,11,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step296388 : Forces 13 101 13 [1,3,0,6,10,8,0,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373585⟩, True.intro⟩, step373586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205251 : Forces 13 101 12 [1,3,0,6,10,8,0,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296388
  decide +kernel

theorem step205252 : Forces 13 101 12 [1,3,0,6,10,8,0,0,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130170 : Forces 13 101 11 [1,3,0,6,10,8,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205250⟩, step205251⟩, step205252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205253 : Forces 13 101 12 [1,3,0,6,0,8,10,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step205254 : Forces 13 101 12 [1,3,11,6,0,8,10,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373587 : Forces 13 101 14 [1,3,0,6,11,8,10,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373588 : Forces 13 101 14 [1,3,13,6,11,8,10,0,0,5,7,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step437295 : Forces 13 101 16 [1,3,0,6,11,8,10,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437296 : Forces 13 101 16 [1,3,15,6,11,8,10,13,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step437297 : Forces 13 101 16 [1,3,0,6,11,8,10,13,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step416377 : Forces 13 101 15 [1,3,0,6,11,8,10,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step437295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373589 : Forces 13 101 14 [1,3,0,6,11,8,10,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416377
  decide +kernel

theorem step373590 : Forces 13 101 14 [1,3,0,6,11,8,10,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step296389 : Forces 13 101 13 [1,3,0,6,11,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373589⟩, step373590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205255 : Forces 13 101 12 [1,3,0,6,11,8,10,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296389
  decide +kernel

theorem step373591 : Forces 13 101 14 [1,3,0,6,0,8,10,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373592 : Forces 13 101 14 [1,3,13,6,0,8,10,11,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0x1525281a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step373593 : Forces 13 101 14 [1,3,0,6,13,8,10,11,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step373594 : Forces 13 101 14 [1,3,0,6,0,8,10,11,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step296390 : Forces 13 101 13 [1,3,0,6,0,8,10,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373592⟩, True.intro⟩, step373593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205256 : Forces 13 101 12 [1,3,0,6,0,8,10,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296390
  decide +kernel

theorem step373595 : Forces 13 101 14 [1,3,0,6,0,8,10,0,11,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step373596 : Forces 13 101 14 [1,3,13,6,0,8,10,0,11,5,7,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step437298 : Forces 13 101 16 [1,3,0,6,13,8,10,0,11,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437299 : Forces 13 101 16 [1,3,15,6,13,8,10,0,11,5,7,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step437300 : Forces 13 101 16 [1,3,0,6,13,8,10,15,11,5,7,2] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step416378 : Forces 13 101 15 [1,3,0,6,13,8,10,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step437298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373597 : Forces 13 101 14 [1,3,0,6,13,8,10,0,11,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416378
  decide +kernel

theorem step373598 : Forces 13 101 14 [1,3,0,6,0,8,10,13,11,5,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step296391 : Forces 13 101 13 [1,3,0,6,0,8,10,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step373595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373596⟩, True.intro⟩, step373597⟩, True.intro⟩, True.intro⟩, step373598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205257 : Forces 13 101 12 [1,3,0,6,0,8,10,0,11,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296391
  decide +kernel

theorem step130171 : Forces 13 101 11 [1,3,0,6,0,8,10,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205254⟩, True.intro⟩, step205255⟩, True.intro⟩, True.intro⟩, step205256⟩, step205257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205258 : Forces 13 101 12 [1,3,0,6,0,8,0,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205259 : Forces 13 101 12 [1,3,11,6,0,8,0,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373599 : Forces 13 101 14 [1,3,0,6,11,8,0,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373600 : Forces 13 101 14 [1,3,13,6,11,8,0,10,0,5,7,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step437301 : Forces 13 101 16 [1,3,0,6,11,8,13,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437302 : Forces 13 101 16 [1,3,15,6,11,8,13,10,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step437303 : Forces 13 101 16 [1,3,0,6,11,8,13,10,15,5,7,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step416379 : Forces 13 101 15 [1,3,0,6,11,8,13,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step437301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373601 : Forces 13 101 14 [1,3,0,6,11,8,13,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416379
  decide +kernel

theorem step373602 : Forces 13 101 14 [1,3,0,6,11,8,0,10,13,5,7,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step296392 : Forces 13 101 13 [1,3,0,6,11,8,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373601⟩, True.intro⟩, step373602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205260 : Forces 13 101 12 [1,3,0,6,11,8,0,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296392
  decide +kernel

theorem step373603 : Forces 13 101 14 [1,3,0,6,0,8,11,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373604 : Forces 13 101 14 [1,3,13,6,0,8,11,10,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step373605 : Forces 13 101 14 [1,3,0,6,13,8,11,10,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step437304 : Forces 13 101 16 [1,3,0,6,0,8,11,10,13,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step437305 : Forces 13 101 16 [1,3,15,6,0,8,11,10,13,5,7,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step437306 : Forces 13 101 16 [1,3,0,6,15,8,11,10,13,5,7,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step416380 : Forces 13 101 15 [1,3,0,6,0,8,11,10,13,5,7,2] [] Required := by
  refine splitGap ?_ step437304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437305⟩, True.intro⟩, step437306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373606 : Forces 13 101 14 [1,3,0,6,0,8,11,10,13,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416380
  decide +kernel

theorem step296393 : Forces 13 101 13 [1,3,0,6,0,8,11,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373604⟩, True.intro⟩, step373605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205261 : Forces 13 101 12 [1,3,0,6,0,8,11,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296393
  decide +kernel

theorem step205262 : Forces 13 101 12 [1,3,0,6,0,8,0,10,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step130172 : Forces 13 101 11 [1,3,0,6,0,8,0,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step205258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205259⟩, True.intro⟩, step205260⟩, True.intro⟩, step205261⟩, True.intro⟩, step205262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130173 : Forces 13 101 11 [1,3,0,6,0,8,0,0,10,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] ?_
  decide +kernel

theorem step71771 : Forces 13 101 10 [1,3,0,6,0,8,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step130168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130169⟩, True.intro⟩, step130170⟩, True.intro⟩, step130171⟩, step130172⟩, step130173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33406 : Forces 13 101 9 [1,3,0,6,0,8,0,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step71771
  decide +kernel

theorem step130174 : Forces 13 101 11 [1,3,0,6,0,0,8,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step130175 : Forces 13 101 11 [1,3,10,6,0,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205263 : Forces 13 101 12 [1,3,0,6,10,0,8,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205264 : Forces 13 101 12 [1,3,11,6,10,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373607 : Forces 13 101 14 [1,3,0,6,10,11,8,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373608 : Forces 13 101 14 [1,3,13,6,10,11,8,0,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step373609 : Forces 13 101 14 [1,3,0,6,10,11,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step373610 : Forces 13 101 14 [1,3,0,6,10,11,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296394 : Forces 13 101 13 [1,3,0,6,10,11,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373609⟩, step373610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205265 : Forces 13 101 12 [1,3,0,6,10,11,8,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296394
  decide +kernel

theorem step373611 : Forces 13 101 14 [1,3,0,6,10,0,8,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373612 : Forces 13 101 14 [1,3,13,6,10,0,8,11,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step437307 : Forces 13 101 16 [1,3,0,6,10,13,8,11,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437308 : Forces 13 101 16 [1,3,15,6,10,13,8,11,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437309 : Forces 13 101 16 [1,3,0,6,10,13,8,11,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step416381 : Forces 13 101 15 [1,3,0,6,10,13,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step437307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373613 : Forces 13 101 14 [1,3,0,6,10,13,8,11,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416381
  decide +kernel

theorem step437310 : Forces 13 101 16 [1,3,0,6,10,0,8,11,13,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437311 : Forces 13 101 16 [1,3,15,6,10,0,8,11,13,5,7,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step437312 : Forces 13 101 16 [1,3,0,6,10,15,8,11,13,5,7,2] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step416382 : Forces 13 101 15 [1,3,0,6,10,0,8,11,13,5,7,2] [] Required := by
  refine splitGap ?_ step437310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437311⟩, True.intro⟩, True.intro⟩, step437312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373614 : Forces 13 101 14 [1,3,0,6,10,0,8,11,13,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416382
  decide +kernel

theorem step296395 : Forces 13 101 13 [1,3,0,6,10,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373612⟩, True.intro⟩, True.intro⟩, step373613⟩, True.intro⟩, True.intro⟩, step373614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205266 : Forces 13 101 12 [1,3,0,6,10,0,8,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296395
  decide +kernel

theorem step205267 : Forces 13 101 12 [1,3,0,6,10,0,8,0,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130176 : Forces 13 101 11 [1,3,0,6,10,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205264⟩, True.intro⟩, True.intro⟩, step205265⟩, True.intro⟩, step205266⟩, step205267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205268 : Forces 13 101 12 [1,3,0,6,0,10,8,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step205269 : Forces 13 101 12 [1,3,11,6,0,10,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373615 : Forces 13 101 14 [1,3,0,6,11,10,8,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373616 : Forces 13 101 14 [1,3,13,6,11,10,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step373617 : Forces 13 101 14 [1,3,0,6,11,10,8,13,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step373618 : Forces 13 101 14 [1,3,0,6,11,10,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296396 : Forces 13 101 13 [1,3,0,6,11,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373617⟩, step373618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205270 : Forces 13 101 12 [1,3,0,6,11,10,8,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296396
  decide +kernel

theorem step373619 : Forces 13 101 14 [1,3,0,6,0,10,8,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373620 : Forces 13 101 14 [1,3,13,6,0,10,8,11,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step373621 : Forces 13 101 14 [1,3,0,6,13,10,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step373622 : Forces 13 101 14 [1,3,0,6,0,10,8,11,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step296397 : Forces 13 101 13 [1,3,0,6,0,10,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373620⟩, True.intro⟩, step373621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205271 : Forces 13 101 12 [1,3,0,6,0,10,8,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296397
  decide +kernel

theorem step373623 : Forces 13 101 14 [1,3,0,6,0,10,8,0,11,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step373624 : Forces 13 101 14 [1,3,13,6,0,10,8,0,11,5,7,2] [] Required := by
  refine collision 0 4 8 11 23 ?_
  decide +kernel

theorem step373625 : Forces 13 101 14 [1,3,0,6,13,10,8,0,11,5,7,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step437313 : Forces 13 101 16 [1,3,0,6,0,10,8,13,11,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step437314 : Forces 13 101 16 [1,3,15,6,0,10,8,13,11,5,7,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step437315 : Forces 13 101 16 [1,3,0,6,15,10,8,13,11,5,7,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step416383 : Forces 13 101 15 [1,3,0,6,0,10,8,13,11,5,7,2] [] Required := by
  refine splitGap ?_ step437313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437314⟩, True.intro⟩, step437315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373626 : Forces 13 101 14 [1,3,0,6,0,10,8,13,11,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416383
  decide +kernel

theorem step296398 : Forces 13 101 13 [1,3,0,6,0,10,8,0,11,5,7,2] [] Required := by
  refine splitGap ?_ step373623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373624⟩, True.intro⟩, step373625⟩, True.intro⟩, True.intro⟩, step373626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205272 : Forces 13 101 12 [1,3,0,6,0,10,8,0,11,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296398
  decide +kernel

theorem step130177 : Forces 13 101 11 [1,3,0,6,0,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205269⟩, True.intro⟩, step205270⟩, True.intro⟩, True.intro⟩, step205271⟩, step205272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205273 : Forces 13 101 12 [1,3,0,6,0,0,8,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step205274 : Forces 13 101 12 [1,3,11,6,0,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373627 : Forces 13 101 14 [1,3,0,6,11,0,8,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373628 : Forces 13 101 14 [1,3,13,6,11,0,8,10,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step437316 : Forces 13 101 16 [1,3,0,6,11,13,8,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437317 : Forces 13 101 16 [1,3,15,6,11,13,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437318 : Forces 13 101 16 [1,3,0,6,11,13,8,10,15,5,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step416384 : Forces 13 101 15 [1,3,0,6,11,13,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step437316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373629 : Forces 13 101 14 [1,3,0,6,11,13,8,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416384
  decide +kernel

theorem step373630 : Forces 13 101 14 [1,3,0,6,11,0,8,10,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296399 : Forces 13 101 13 [1,3,0,6,11,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373628⟩, True.intro⟩, True.intro⟩, step373629⟩, True.intro⟩, True.intro⟩, step373630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205275 : Forces 13 101 12 [1,3,0,6,11,0,8,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296399
  decide +kernel

theorem step373631 : Forces 13 101 14 [1,3,0,6,0,11,8,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373632 : Forces 13 101 14 [1,3,13,6,0,11,8,10,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step373633 : Forces 13 101 14 [1,3,0,6,13,11,8,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step373634 : Forces 13 101 14 [1,3,0,6,0,11,8,10,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296400 : Forces 13 101 13 [1,3,0,6,0,11,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373632⟩, True.intro⟩, step373633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205276 : Forces 13 101 12 [1,3,0,6,0,11,8,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296400
  decide +kernel

theorem step205277 : Forces 13 101 12 [1,3,0,6,0,0,8,10,11,5,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step130178 : Forces 13 101 11 [1,3,0,6,0,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step205273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205274⟩, True.intro⟩, step205275⟩, step205276⟩, True.intro⟩, True.intro⟩, step205277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130179 : Forces 13 101 11 [1,3,0,6,0,0,8,0,10,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x4c841c79a294824418820c2),(5000,p 0x21081a294a)] ?_
  decide +kernel

theorem step71772 : Forces 13 101 10 [1,3,0,6,0,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step130174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130175⟩, True.intro⟩, step130176⟩, step130177⟩, True.intro⟩, step130178⟩, step130179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33407 : Forces 13 101 9 [1,3,0,6,0,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step71772
  decide +kernel

theorem step130180 : Forces 13 101 11 [1,3,0,6,0,0,0,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step130181 : Forces 13 101 11 [1,3,10,6,0,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205278 : Forces 13 101 12 [1,3,0,6,10,0,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step205279 : Forces 13 101 12 [1,3,11,6,10,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373635 : Forces 13 101 14 [1,3,0,6,10,11,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373636 : Forces 13 101 14 [1,3,13,6,10,11,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step373637 : Forces 13 101 14 [1,3,0,6,10,11,13,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step373638 : Forces 13 101 14 [1,3,0,6,10,11,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296401 : Forces 13 101 13 [1,3,0,6,10,11,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373637⟩, True.intro⟩, step373638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205280 : Forces 13 101 12 [1,3,0,6,10,11,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296401
  decide +kernel

theorem step373639 : Forces 13 101 14 [1,3,0,6,10,0,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373640 : Forces 13 101 14 [1,3,13,6,10,0,11,8,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step437319 : Forces 13 101 16 [1,3,0,6,10,13,11,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437320 : Forces 13 101 16 [1,3,15,6,10,13,11,8,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437321 : Forces 13 101 16 [1,3,0,6,10,13,11,8,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step416385 : Forces 13 101 15 [1,3,0,6,10,13,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373641 : Forces 13 101 14 [1,3,0,6,10,13,11,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416385
  decide +kernel

theorem step373642 : Forces 13 101 14 [1,3,0,6,10,0,11,8,13,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x44731431882c518828c2),(3,p 0x318c)] ?_
  decide +kernel

theorem step296402 : Forces 13 101 13 [1,3,0,6,10,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373640⟩, True.intro⟩, True.intro⟩, step373641⟩, True.intro⟩, True.intro⟩, step373642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205281 : Forces 13 101 12 [1,3,0,6,10,0,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296402
  decide +kernel

theorem step205282 : Forces 13 101 12 [1,3,0,6,10,0,0,8,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130182 : Forces 13 101 11 [1,3,0,6,10,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205279⟩, True.intro⟩, True.intro⟩, step205280⟩, step205281⟩, True.intro⟩, step205282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205283 : Forces 13 101 12 [1,3,0,6,0,10,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205284 : Forces 13 101 12 [1,3,11,6,0,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373643 : Forces 13 101 14 [1,3,0,6,11,10,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373644 : Forces 13 101 14 [1,3,13,6,11,10,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step373645 : Forces 13 101 14 [1,3,0,6,11,10,13,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step373646 : Forces 13 101 14 [1,3,0,6,11,10,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296403 : Forces 13 101 13 [1,3,0,6,11,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373645⟩, True.intro⟩, step373646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205285 : Forces 13 101 12 [1,3,0,6,11,10,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296403
  decide +kernel

theorem step373647 : Forces 13 101 14 [1,3,0,6,0,10,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373648 : Forces 13 101 14 [1,3,13,6,0,10,11,8,0,5,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step373649 : Forces 13 101 14 [1,3,0,6,13,10,11,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step373650 : Forces 13 101 14 [1,3,0,6,0,10,11,8,13,5,7,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step296404 : Forces 13 101 13 [1,3,0,6,0,10,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373648⟩, True.intro⟩, step373649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205286 : Forces 13 101 12 [1,3,0,6,0,10,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296404
  decide +kernel

theorem step205287 : Forces 13 101 12 [1,3,0,6,0,10,0,8,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step130183 : Forces 13 101 11 [1,3,0,6,0,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205284⟩, True.intro⟩, step205285⟩, True.intro⟩, step205286⟩, True.intro⟩, step205287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205288 : Forces 13 101 12 [1,3,0,6,0,0,10,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step205289 : Forces 13 101 12 [1,3,11,6,0,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373651 : Forces 13 101 14 [1,3,0,6,11,0,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373652 : Forces 13 101 14 [1,3,13,6,11,0,10,8,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step437322 : Forces 13 101 16 [1,3,0,6,11,13,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437323 : Forces 13 101 16 [1,3,15,6,11,13,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437324 : Forces 13 101 16 [1,3,0,6,11,13,10,8,15,5,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step416386 : Forces 13 101 15 [1,3,0,6,11,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373653 : Forces 13 101 14 [1,3,0,6,11,13,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416386
  decide +kernel

theorem step373654 : Forces 13 101 14 [1,3,0,6,11,0,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296405 : Forces 13 101 13 [1,3,0,6,11,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373652⟩, True.intro⟩, True.intro⟩, step373653⟩, True.intro⟩, True.intro⟩, step373654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205290 : Forces 13 101 12 [1,3,0,6,11,0,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296405
  decide +kernel

theorem step373655 : Forces 13 101 14 [1,3,0,6,0,11,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step373656 : Forces 13 101 14 [1,3,13,6,0,11,10,8,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0x1525281a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step437325 : Forces 13 101 16 [1,3,0,6,13,11,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437326 : Forces 13 101 16 [1,3,15,6,13,11,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437327 : Forces 13 101 16 [1,3,0,6,13,11,10,8,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step416387 : Forces 13 101 15 [1,3,0,6,13,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373657 : Forces 13 101 14 [1,3,0,6,13,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416387
  decide +kernel

theorem step373658 : Forces 13 101 14 [1,3,0,6,0,11,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296406 : Forces 13 101 13 [1,3,0,6,0,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373656⟩, True.intro⟩, step373657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205291 : Forces 13 101 12 [1,3,0,6,0,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296406
  decide +kernel

theorem step205292 : Forces 13 101 12 [1,3,0,6,0,0,10,8,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step130184 : Forces 13 101 11 [1,3,0,6,0,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205289⟩, True.intro⟩, step205290⟩, step205291⟩, True.intro⟩, True.intro⟩, step205292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130185 : Forces 13 101 11 [1,3,0,6,0,0,0,8,10,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step71773 : Forces 13 101 10 [1,3,0,6,0,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step130180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130181⟩, True.intro⟩, step130182⟩, step130183⟩, step130184⟩, True.intro⟩, step130185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33408 : Forces 13 101 9 [1,3,0,6,0,0,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step71773
  decide +kernel

theorem step33409 : Forces 13 101 9 [1,3,0,6,0,0,0,0,8,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14714 : Forces 13 101 8 [1,3,0,6,0,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step33403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33404⟩, True.intro⟩, step33405⟩, step33406⟩, step33407⟩, step33408⟩, step33409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14715 : Forces 13 101 8 [1,3,0,0,6,0,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
