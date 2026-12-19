import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24657 : Forces 13 101 9 [1,2,0,0,0,0,0,6,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step24658 : Forces 13 101 9 [1,2,8,0,0,0,0,6,7,0,5,4] [] Required := by
  refine priced 2 [(1,p 0xa52889a5922106),(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step106821 : Forces 13 101 11 [1,2,0,8,0,0,0,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step106822 : Forces 13 101 11 [1,2,10,8,0,0,0,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173169 : Forces 13 101 12 [1,2,0,8,10,0,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173170 : Forces 13 101 12 [1,2,11,8,10,0,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261228 : Forces 13 101 13 [1,2,0,8,10,11,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261229 : Forces 13 101 13 [1,2,12,8,10,11,0,6,7,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step261230 : Forces 13 101 13 [1,2,0,8,10,11,12,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261231 : Forces 13 101 13 [1,2,0,8,10,11,0,6,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173171 : Forces 13 101 12 [1,2,0,8,10,11,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261230⟩, True.intro⟩, True.intro⟩, step261231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261232 : Forces 13 101 13 [1,2,0,8,10,0,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261233 : Forces 13 101 13 [1,2,12,8,10,0,11,6,7,0,5,4] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904473143188),(1428,p 0x318c)] ?_
  decide +kernel

theorem step405518 : Forces 13 101 15 [1,2,0,8,10,12,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405519 : Forces 13 101 15 [1,2,14,8,10,12,11,6,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405520 : Forces 13 101 15 [1,2,0,8,10,12,11,6,7,14,5,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step352422 : Forces 13 101 14 [1,2,0,8,10,12,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261234 : Forces 13 101 13 [1,2,0,8,10,12,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352422
  decide +kernel

theorem step261235 : Forces 13 101 13 [1,2,0,8,10,0,11,6,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173172 : Forces 13 101 12 [1,2,0,8,10,0,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261233⟩, True.intro⟩, True.intro⟩, step261234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173173 : Forces 13 101 12 [1,2,0,8,10,0,0,6,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106823 : Forces 13 101 11 [1,2,0,8,10,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173170⟩, True.intro⟩, True.intro⟩, step173171⟩, step173172⟩, True.intro⟩, True.intro⟩, step173173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173174 : Forces 13 101 12 [1,2,0,8,0,10,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173175 : Forces 13 101 12 [1,2,11,8,0,10,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261236 : Forces 13 101 13 [1,2,0,8,11,10,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261237 : Forces 13 101 13 [1,2,12,8,11,10,0,6,7,0,5,4] [] Required := by
  refine priced 9999 [(1111,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step405521 : Forces 13 101 15 [1,2,0,8,11,10,12,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405522 : Forces 13 101 15 [1,2,14,8,11,10,12,6,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step405523 : Forces 13 101 15 [1,2,0,8,11,10,12,6,7,14,5,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step352423 : Forces 13 101 14 [1,2,0,8,11,10,12,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261238 : Forces 13 101 13 [1,2,0,8,11,10,12,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352423
  decide +kernel

theorem step261239 : Forces 13 101 13 [1,2,0,8,11,10,0,6,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173176 : Forces 13 101 12 [1,2,0,8,11,10,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261238⟩, True.intro⟩, True.intro⟩, step261239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261240 : Forces 13 101 13 [1,2,0,8,0,10,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261241 : Forces 13 101 13 [1,2,12,8,0,10,11,6,7,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step405524 : Forces 13 101 15 [1,2,0,8,12,10,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405525 : Forces 13 101 15 [1,2,14,8,12,10,11,6,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405526 : Forces 13 101 15 [1,2,0,8,12,10,11,6,7,14,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step352424 : Forces 13 101 14 [1,2,0,8,12,10,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261242 : Forces 13 101 13 [1,2,0,8,12,10,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352424
  decide +kernel

theorem step261243 : Forces 13 101 13 [1,2,0,8,0,10,11,6,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173177 : Forces 13 101 12 [1,2,0,8,0,10,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261241⟩, True.intro⟩, step261242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173178 : Forces 13 101 12 [1,2,0,8,0,10,0,6,7,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106824 : Forces 13 101 11 [1,2,0,8,0,10,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173175⟩, True.intro⟩, step173176⟩, True.intro⟩, step173177⟩, True.intro⟩, True.intro⟩, step173178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173179 : Forces 13 101 12 [1,2,0,8,0,0,10,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173180 : Forces 13 101 12 [1,2,11,8,0,0,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261244 : Forces 13 101 13 [1,2,0,8,11,0,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261245 : Forces 13 101 13 [1,2,12,8,11,0,10,6,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261246 : Forces 13 101 13 [1,2,0,8,11,12,10,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261247 : Forces 13 101 13 [1,2,0,8,11,0,10,6,7,12,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step173181 : Forces 13 101 12 [1,2,0,8,11,0,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261245⟩, True.intro⟩, True.intro⟩, step261246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261248 : Forces 13 101 13 [1,2,0,8,0,11,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261249 : Forces 13 101 13 [1,2,12,8,0,11,10,6,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261250 : Forces 13 101 13 [1,2,0,8,12,11,10,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261251 : Forces 13 101 13 [1,2,0,8,0,11,10,6,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173182 : Forces 13 101 12 [1,2,0,8,0,11,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261249⟩, True.intro⟩, step261250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173183 : Forces 13 101 12 [1,2,0,8,0,0,10,6,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106825 : Forces 13 101 11 [1,2,0,8,0,0,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173180⟩, True.intro⟩, step173181⟩, step173182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106826 : Forces 13 101 11 [1,2,0,8,0,0,0,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step55054 : Forces 13 101 10 [1,2,0,8,0,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step106821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106822⟩, True.intro⟩, step106823⟩, step106824⟩, step106825⟩, True.intro⟩, True.intro⟩, step106826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24659 : Forces 13 101 9 [1,2,0,8,0,0,0,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55054
  decide +kernel

theorem step106827 : Forces 13 101 11 [1,2,0,0,8,0,0,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step106828 : Forces 13 101 11 [1,2,10,0,8,0,0,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173184 : Forces 13 101 12 [1,2,0,10,8,0,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173185 : Forces 13 101 12 [1,2,11,10,8,0,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261252 : Forces 13 101 13 [1,2,0,10,8,11,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261253 : Forces 13 101 13 [1,2,12,10,8,11,0,6,7,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step261254 : Forces 13 101 13 [1,2,0,10,8,11,12,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261255 : Forces 13 101 13 [1,2,0,10,8,11,0,6,7,12,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step173186 : Forces 13 101 12 [1,2,0,10,8,11,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261254⟩, True.intro⟩, True.intro⟩, step261255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261256 : Forces 13 101 13 [1,2,0,10,8,0,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261257 : Forces 13 101 13 [1,2,12,10,8,0,11,6,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405527 : Forces 13 101 15 [1,2,0,10,8,12,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405528 : Forces 13 101 15 [1,2,14,10,8,12,11,6,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step405529 : Forces 13 101 15 [1,2,0,10,8,12,11,6,7,14,5,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step352425 : Forces 13 101 14 [1,2,0,10,8,12,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261258 : Forces 13 101 13 [1,2,0,10,8,12,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352425
  decide +kernel

theorem step261259 : Forces 13 101 13 [1,2,0,10,8,0,11,6,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173187 : Forces 13 101 12 [1,2,0,10,8,0,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261257⟩, True.intro⟩, True.intro⟩, step261258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173188 : Forces 13 101 12 [1,2,0,10,8,0,0,6,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106829 : Forces 13 101 11 [1,2,0,10,8,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173185⟩, True.intro⟩, True.intro⟩, step173186⟩, step173187⟩, True.intro⟩, True.intro⟩, step173188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173189 : Forces 13 101 12 [1,2,0,0,8,10,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173190 : Forces 13 101 12 [1,2,11,0,8,10,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261260 : Forces 13 101 13 [1,2,0,11,8,10,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261261 : Forces 13 101 13 [1,2,12,11,8,10,0,6,7,0,5,4] [] Required := by
  refine priced 9999 [(1111,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step261262 : Forces 13 101 13 [1,2,0,11,8,10,12,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step261263 : Forces 13 101 13 [1,2,0,11,8,10,0,6,7,12,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step173191 : Forces 13 101 12 [1,2,0,11,8,10,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261262⟩, True.intro⟩, True.intro⟩, step261263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261264 : Forces 13 101 13 [1,2,0,0,8,10,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261265 : Forces 13 101 13 [1,2,12,0,8,10,11,6,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step405530 : Forces 13 101 15 [1,2,0,12,8,10,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405531 : Forces 13 101 15 [1,2,14,12,8,10,11,6,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405532 : Forces 13 101 15 [1,2,0,12,8,10,11,6,7,14,5,4] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step352426 : Forces 13 101 14 [1,2,0,12,8,10,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261266 : Forces 13 101 13 [1,2,0,12,8,10,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352426
  decide +kernel

theorem step261267 : Forces 13 101 13 [1,2,0,0,8,10,11,6,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173192 : Forces 13 101 12 [1,2,0,0,8,10,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261265⟩, step261266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173193 : Forces 13 101 12 [1,2,0,0,8,10,0,6,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step106830 : Forces 13 101 11 [1,2,0,0,8,10,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173190⟩, step173191⟩, True.intro⟩, True.intro⟩, step173192⟩, True.intro⟩, True.intro⟩, step173193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173194 : Forces 13 101 12 [1,2,0,0,8,0,10,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173195 : Forces 13 101 12 [1,2,11,0,8,0,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261268 : Forces 13 101 13 [1,2,0,11,8,0,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261269 : Forces 13 101 13 [1,2,12,11,8,0,10,6,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step405533 : Forces 13 101 15 [1,2,0,11,8,12,10,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405534 : Forces 13 101 15 [1,2,14,11,8,12,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step405535 : Forces 13 101 15 [1,2,0,11,8,12,10,6,7,14,5,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step352427 : Forces 13 101 14 [1,2,0,11,8,12,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261270 : Forces 13 101 13 [1,2,0,11,8,12,10,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352427
  decide +kernel

theorem step261271 : Forces 13 101 13 [1,2,0,11,8,0,10,6,7,12,5,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step173196 : Forces 13 101 12 [1,2,0,11,8,0,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261269⟩, True.intro⟩, True.intro⟩, step261270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261272 : Forces 13 101 13 [1,2,0,0,8,11,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261273 : Forces 13 101 13 [1,2,12,0,8,11,10,6,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step405536 : Forces 13 101 15 [1,2,0,12,8,11,10,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405537 : Forces 13 101 15 [1,2,14,12,8,11,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step405538 : Forces 13 101 15 [1,2,0,12,8,11,10,6,7,14,5,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step352428 : Forces 13 101 14 [1,2,0,12,8,11,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261274 : Forces 13 101 13 [1,2,0,12,8,11,10,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352428
  decide +kernel

theorem step261275 : Forces 13 101 13 [1,2,0,0,8,11,10,6,7,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173197 : Forces 13 101 12 [1,2,0,0,8,11,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261273⟩, step261274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173198 : Forces 13 101 12 [1,2,0,0,8,0,10,6,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106831 : Forces 13 101 11 [1,2,0,0,8,0,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173195⟩, step173196⟩, True.intro⟩, step173197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106832 : Forces 13 101 11 [1,2,0,0,8,0,0,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step55055 : Forces 13 101 10 [1,2,0,0,8,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step106827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106828⟩, step106829⟩, True.intro⟩, step106830⟩, step106831⟩, True.intro⟩, True.intro⟩, step106832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24660 : Forces 13 101 9 [1,2,0,0,8,0,0,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55055
  decide +kernel

theorem step106833 : Forces 13 101 11 [1,2,0,0,0,8,0,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106834 : Forces 13 101 11 [1,2,10,0,0,8,0,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173199 : Forces 13 101 12 [1,2,0,10,0,8,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173200 : Forces 13 101 12 [1,2,11,10,0,8,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261276 : Forces 13 101 13 [1,2,0,10,11,8,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444649 : Forces 13 101 17 [1,2,12,10,11,8,0,6,7,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444650 : Forces 13 101 17 [1,2,12,10,11,8,16,6,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step444651 : Forces 13 101 17 [1,2,12,10,11,8,0,6,7,16,5,4] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step432796 : Forces 13 101 16 [1,2,12,10,11,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step444649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444650⟩, True.intro⟩, True.intro⟩, step444651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405539 : Forces 13 101 15 [1,2,12,10,11,8,0,6,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step432796
  decide +kernel

theorem step352429 : Forces 13 101 14 [1,2,12,10,11,8,0,6,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step405539
  decide +kernel

theorem step261277 : Forces 13 101 13 [1,2,12,10,11,8,0,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352429
  decide +kernel

theorem step405540 : Forces 13 101 15 [1,2,0,10,11,8,12,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405541 : Forces 13 101 15 [1,2,14,10,11,8,12,6,7,0,5,4] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step405542 : Forces 13 101 15 [1,2,0,10,11,8,12,6,7,14,5,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step352430 : Forces 13 101 14 [1,2,0,10,11,8,12,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261278 : Forces 13 101 13 [1,2,0,10,11,8,12,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352430
  decide +kernel

theorem step261279 : Forces 13 101 13 [1,2,0,10,11,8,0,6,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173201 : Forces 13 101 12 [1,2,0,10,11,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261278⟩, True.intro⟩, True.intro⟩, step261279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261280 : Forces 13 101 13 [1,2,0,10,0,8,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261281 : Forces 13 101 13 [1,2,12,10,0,8,11,6,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405543 : Forces 13 101 15 [1,2,0,10,12,8,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405544 : Forces 13 101 15 [1,2,14,10,12,8,11,6,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step405545 : Forces 13 101 15 [1,2,0,10,12,8,11,6,7,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step352431 : Forces 13 101 14 [1,2,0,10,12,8,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261282 : Forces 13 101 13 [1,2,0,10,12,8,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352431
  decide +kernel

theorem step261283 : Forces 13 101 13 [1,2,0,10,0,8,11,6,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173202 : Forces 13 101 12 [1,2,0,10,0,8,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261281⟩, True.intro⟩, step261282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173203 : Forces 13 101 12 [1,2,0,10,0,8,0,6,7,11,5,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step106835 : Forces 13 101 11 [1,2,0,10,0,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173200⟩, True.intro⟩, step173201⟩, True.intro⟩, step173202⟩, True.intro⟩, True.intro⟩, step173203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173204 : Forces 13 101 12 [1,2,0,0,10,8,0,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173205 : Forces 13 101 12 [1,2,11,0,10,8,0,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261284 : Forces 13 101 13 [1,2,0,11,10,8,0,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444652 : Forces 13 101 17 [1,2,12,11,10,8,0,6,7,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444653 : Forces 13 101 17 [1,2,12,11,10,8,16,6,7,0,5,4] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step444654 : Forces 13 101 17 [1,2,12,11,10,8,0,6,7,16,5,4] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step432797 : Forces 13 101 16 [1,2,12,11,10,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step444652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444653⟩, True.intro⟩, True.intro⟩, step444654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405546 : Forces 13 101 15 [1,2,12,11,10,8,0,6,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step432797
  decide +kernel

theorem step352432 : Forces 13 101 14 [1,2,12,11,10,8,0,6,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step405546
  decide +kernel

theorem step261285 : Forces 13 101 13 [1,2,12,11,10,8,0,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352432
  decide +kernel

theorem step261286 : Forces 13 101 13 [1,2,0,11,10,8,12,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step261287 : Forces 13 101 13 [1,2,0,11,10,8,0,6,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173206 : Forces 13 101 12 [1,2,0,11,10,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261286⟩, True.intro⟩, True.intro⟩, step261287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261288 : Forces 13 101 13 [1,2,0,0,10,8,11,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261289 : Forces 13 101 13 [1,2,12,0,10,8,11,6,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step405547 : Forces 13 101 15 [1,2,0,12,10,8,11,6,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405548 : Forces 13 101 15 [1,2,14,12,10,8,11,6,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405549 : Forces 13 101 15 [1,2,0,12,10,8,11,6,7,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step352433 : Forces 13 101 14 [1,2,0,12,10,8,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step405547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261290 : Forces 13 101 13 [1,2,0,12,10,8,11,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352433
  decide +kernel

theorem step261291 : Forces 13 101 13 [1,2,0,0,10,8,11,6,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173207 : Forces 13 101 12 [1,2,0,0,10,8,11,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261289⟩, step261290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173208 : Forces 13 101 12 [1,2,0,0,10,8,0,6,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step106836 : Forces 13 101 11 [1,2,0,0,10,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173205⟩, step173206⟩, True.intro⟩, True.intro⟩, step173207⟩, True.intro⟩, True.intro⟩, step173208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173209 : Forces 13 101 12 [1,2,0,0,0,8,10,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173210 : Forces 13 101 12 [1,2,11,0,0,8,10,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261292 : Forces 13 101 13 [1,2,0,11,0,8,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261293 : Forces 13 101 13 [1,2,12,11,0,8,10,6,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step261294 : Forces 13 101 13 [1,2,0,11,12,8,10,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261295 : Forces 13 101 13 [1,2,0,11,0,8,10,6,7,12,5,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step173211 : Forces 13 101 12 [1,2,0,11,0,8,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261293⟩, True.intro⟩, step261294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261296 : Forces 13 101 13 [1,2,0,0,11,8,10,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261297 : Forces 13 101 13 [1,2,12,0,11,8,10,6,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step261298 : Forces 13 101 13 [1,2,0,12,11,8,10,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261299 : Forces 13 101 13 [1,2,0,0,11,8,10,6,7,12,5,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step173212 : Forces 13 101 12 [1,2,0,0,11,8,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261297⟩, step261298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173213 : Forces 13 101 12 [1,2,0,0,0,8,10,6,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106837 : Forces 13 101 11 [1,2,0,0,0,8,10,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173210⟩, step173211⟩, step173212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106838 : Forces 13 101 11 [1,2,0,0,0,8,0,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step55056 : Forces 13 101 10 [1,2,0,0,0,8,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step106833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106834⟩, step106835⟩, step106836⟩, True.intro⟩, step106837⟩, True.intro⟩, True.intro⟩, step106838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24661 : Forces 13 101 9 [1,2,0,0,0,8,0,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55056
  decide +kernel

theorem step106839 : Forces 13 101 11 [1,2,0,0,0,0,8,6,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step106840 : Forces 13 101 11 [1,2,10,0,0,0,8,6,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173214 : Forces 13 101 12 [1,2,0,10,0,0,8,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173215 : Forces 13 101 12 [1,2,11,10,0,0,8,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step173216 : Forces 13 101 12 [1,2,0,10,11,0,8,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step261300 : Forces 13 101 13 [1,2,0,10,0,11,8,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261301 : Forces 13 101 13 [1,2,12,10,0,11,8,6,7,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432798 : Forces 13 101 16 [1,2,0,10,12,11,8,6,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432799 : Forces 13 101 16 [1,2,15,10,12,11,8,6,7,0,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step432800 : Forces 13 101 16 [1,2,0,10,12,11,8,6,7,15,5,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step405550 : Forces 13 101 15 [1,2,0,10,12,11,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step432798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352434 : Forces 13 101 14 [1,2,0,10,12,11,8,6,7,0,5,4] [] Required := by
  refine advance 6 8 ?_ step405550
  decide +kernel

theorem step261302 : Forces 13 101 13 [1,2,0,10,12,11,8,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352434
  decide +kernel

theorem step261303 : Forces 13 101 13 [1,2,0,10,0,11,8,6,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173217 : Forces 13 101 12 [1,2,0,10,0,11,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261301⟩, True.intro⟩, step261302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173218 : Forces 13 101 12 [1,2,0,10,0,0,8,6,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106841 : Forces 13 101 11 [1,2,0,10,0,0,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173215⟩, True.intro⟩, step173216⟩, step173217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173219 : Forces 13 101 12 [1,2,0,0,10,0,8,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173220 : Forces 13 101 12 [1,2,11,0,10,0,8,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step173221 : Forces 13 101 12 [1,2,0,11,10,0,8,6,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step173222 : Forces 13 101 12 [1,2,0,0,10,11,8,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173223 : Forces 13 101 12 [1,2,0,0,10,0,8,6,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106842 : Forces 13 101 11 [1,2,0,0,10,0,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173220⟩, step173221⟩, True.intro⟩, step173222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173224 : Forces 13 101 12 [1,2,0,0,0,10,8,6,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173225 : Forces 13 101 12 [1,2,11,0,0,10,8,6,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261304 : Forces 13 101 13 [1,2,0,11,0,10,8,6,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261305 : Forces 13 101 13 [1,2,12,11,0,10,8,6,7,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432801 : Forces 13 101 16 [1,2,0,11,12,10,8,6,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step432802 : Forces 13 101 16 [1,2,15,11,12,10,8,6,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step432803 : Forces 13 101 16 [1,2,0,11,12,10,8,6,7,15,5,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step405551 : Forces 13 101 15 [1,2,0,11,12,10,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step432801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352435 : Forces 13 101 14 [1,2,0,11,12,10,8,6,7,0,5,4] [] Required := by
  refine advance 6 8 ?_ step405551
  decide +kernel

theorem step261306 : Forces 13 101 13 [1,2,0,11,12,10,8,6,7,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352435
  decide +kernel

theorem step261307 : Forces 13 101 13 [1,2,0,11,0,10,8,6,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173226 : Forces 13 101 12 [1,2,0,11,0,10,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step261304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261305⟩, True.intro⟩, step261306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173227 : Forces 13 101 12 [1,2,0,0,11,10,8,6,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173228 : Forces 13 101 12 [1,2,0,0,0,10,8,6,7,11,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step106843 : Forces 13 101 11 [1,2,0,0,0,10,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step173224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173225⟩, step173226⟩, step173227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106844 : Forces 13 101 11 [1,2,0,0,0,0,8,6,7,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step55057 : Forces 13 101 10 [1,2,0,0,0,0,8,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step106839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106840⟩, step106841⟩, step106842⟩, step106843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24662 : Forces 13 101 9 [1,2,0,0,0,0,8,6,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55057
  decide +kernel

theorem step24663 : Forces 13 101 9 [1,2,0,0,0,0,0,6,7,8,5,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step11075 : Forces 13 101 8 [1,2,0,0,0,0,0,6,7,0,5,4] [] Required := by
  refine splitGap ?_ step24657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24658⟩, step24659⟩, step24660⟩, step24661⟩, step24662⟩, True.intro⟩, True.intro⟩, step24663⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
