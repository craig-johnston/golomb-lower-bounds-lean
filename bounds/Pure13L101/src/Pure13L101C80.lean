import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22970 : Forces 13 101 9 [1,2,0,7,0,0,0,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step22971 : Forces 13 101 9 [1,2,8,7,0,0,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step102158 : Forces 13 101 11 [1,2,0,7,8,0,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step102159 : Forces 13 101 11 [1,2,10,7,8,0,0,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step168164 : Forces 13 101 12 [1,2,0,7,8,10,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168165 : Forces 13 101 12 [1,2,11,7,8,10,0,0,6,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step255461 : Forces 13 101 13 [1,2,0,7,8,10,11,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255462 : Forces 13 101 13 [1,2,12,7,8,10,11,0,6,0,4,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step255463 : Forces 13 101 13 [1,2,0,7,8,10,11,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255464 : Forces 13 101 13 [1,2,0,7,8,10,11,0,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168166 : Forces 13 101 12 [1,2,0,7,8,10,11,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255463⟩, True.intro⟩, step255464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168167 : Forces 13 101 12 [1,2,0,7,8,10,0,11,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step168168 : Forces 13 101 12 [1,2,0,7,8,10,0,0,6,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102160 : Forces 13 101 11 [1,2,0,7,8,10,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168166⟩, step168167⟩, True.intro⟩, step168168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168169 : Forces 13 101 12 [1,2,0,7,8,0,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168170 : Forces 13 101 12 [1,2,11,7,8,0,10,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step255465 : Forces 13 101 13 [1,2,0,7,8,11,10,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255466 : Forces 13 101 13 [1,2,12,7,8,11,10,0,6,0,4,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step350049 : Forces 13 101 14 [1,2,0,7,8,11,10,12,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350050 : Forces 13 101 14 [1,2,13,7,8,11,10,12,6,0,4,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step350051 : Forces 13 101 14 [1,2,0,7,8,11,10,12,6,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step255467 : Forces 13 101 13 [1,2,0,7,8,11,10,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step350049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255468 : Forces 13 101 13 [1,2,0,7,8,11,10,0,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168171 : Forces 13 101 12 [1,2,0,7,8,11,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255467⟩, True.intro⟩, step255468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168172 : Forces 13 101 12 [1,2,0,7,8,0,10,11,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step168173 : Forces 13 101 12 [1,2,0,7,8,0,10,0,6,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102161 : Forces 13 101 11 [1,2,0,7,8,0,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168170⟩, True.intro⟩, True.intro⟩, step168171⟩, True.intro⟩, step168172⟩, True.intro⟩, step168173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102162 : Forces 13 101 11 [1,2,0,7,8,0,0,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step102163 : Forces 13 101 11 [1,2,0,7,8,0,0,0,6,10,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x5d33c7314318824418820c2),(1666,p 0x1e318c)] ?_
  decide +kernel

theorem step51358 : Forces 13 101 10 [1,2,0,7,8,0,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102159⟩, True.intro⟩, True.intro⟩, step102160⟩, step102161⟩, step102162⟩, True.intro⟩, step102163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22972 : Forces 13 101 9 [1,2,0,7,8,0,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51358
  decide +kernel

theorem step102164 : Forces 13 101 11 [1,2,0,7,0,8,0,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102165 : Forces 13 101 11 [1,2,10,7,0,8,0,0,6,0,4,5] [] Required := by
  refine priced 9999 [(256,p 0x19314932992730f1ca40c51862883142),(770,p 0x3262924d320e61e3148),(1025,p 0x62944d11ce61a2948),(770,p 0x4210)] ?_
  decide +kernel

theorem step168174 : Forces 13 101 12 [1,2,0,7,10,8,0,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step168175 : Forces 13 101 12 [1,2,11,7,10,8,0,0,6,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step255469 : Forces 13 101 13 [1,2,0,7,10,8,11,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255470 : Forces 13 101 13 [1,2,12,7,10,8,11,0,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step255471 : Forces 13 101 13 [1,2,0,7,10,8,11,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255472 : Forces 13 101 13 [1,2,0,7,10,8,11,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168176 : Forces 13 101 12 [1,2,0,7,10,8,11,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255471⟩, True.intro⟩, step255472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168177 : Forces 13 101 12 [1,2,0,7,10,8,0,11,6,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step168178 : Forces 13 101 12 [1,2,0,7,10,8,0,0,6,11,4,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step102166 : Forces 13 101 11 [1,2,0,7,10,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168176⟩, step168177⟩, True.intro⟩, step168178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168179 : Forces 13 101 12 [1,2,0,7,0,8,10,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168180 : Forces 13 101 12 [1,2,11,7,0,8,10,0,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step168181 : Forces 13 101 12 [1,2,0,7,11,8,10,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255473 : Forces 13 101 13 [1,2,0,7,0,8,10,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255474 : Forces 13 101 13 [1,2,12,7,0,8,10,11,6,0,4,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step255475 : Forces 13 101 13 [1,2,0,7,12,8,10,11,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255476 : Forces 13 101 13 [1,2,0,7,0,8,10,11,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168182 : Forces 13 101 12 [1,2,0,7,0,8,10,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step255473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255474⟩, True.intro⟩, step255475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168183 : Forces 13 101 12 [1,2,0,7,0,8,10,0,6,11,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102167 : Forces 13 101 11 [1,2,0,7,0,8,10,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168180⟩, True.intro⟩, step168181⟩, True.intro⟩, True.intro⟩, step168182⟩, True.intro⟩, step168183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168184 : Forces 13 101 12 [1,2,0,7,0,8,0,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168185 : Forces 13 101 12 [1,2,11,7,0,8,0,10,6,0,4,5] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step255477 : Forces 13 101 13 [1,2,0,7,11,8,0,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step255478 : Forces 13 101 13 [1,2,12,7,11,8,0,10,6,0,4,5] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step350052 : Forces 13 101 14 [1,2,0,7,11,8,12,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350053 : Forces 13 101 14 [1,2,13,7,11,8,12,10,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350054 : Forces 13 101 14 [1,2,0,7,11,8,12,10,6,13,4,5] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step255479 : Forces 13 101 13 [1,2,0,7,11,8,12,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step350052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255480 : Forces 13 101 13 [1,2,0,7,11,8,0,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168186 : Forces 13 101 12 [1,2,0,7,11,8,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255479⟩, True.intro⟩, True.intro⟩, step255480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255481 : Forces 13 101 13 [1,2,0,7,0,8,11,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255482 : Forces 13 101 13 [1,2,12,7,0,8,11,10,6,0,4,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step255483 : Forces 13 101 13 [1,2,0,7,12,8,11,10,6,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step255484 : Forces 13 101 13 [1,2,0,7,0,8,11,10,6,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step168187 : Forces 13 101 12 [1,2,0,7,0,8,11,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255482⟩, True.intro⟩, step255483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168188 : Forces 13 101 12 [1,2,0,7,0,8,0,10,6,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102168 : Forces 13 101 11 [1,2,0,7,0,8,0,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168185⟩, True.intro⟩, step168186⟩, True.intro⟩, step168187⟩, True.intro⟩, True.intro⟩, step168188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102169 : Forces 13 101 11 [1,2,0,7,0,8,0,0,6,10,4,5] [] Required := by
  refine priced 10002 [(1250,p 0x5d320e61e314824418820c2),(417,p 0x4d11ce61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step51359 : Forces 13 101 10 [1,2,0,7,0,8,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102165⟩, True.intro⟩, step102166⟩, True.intro⟩, step102167⟩, step102168⟩, True.intro⟩, step102169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22973 : Forces 13 101 9 [1,2,0,7,0,8,0,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51359
  decide +kernel

theorem step102170 : Forces 13 101 11 [1,2,0,7,0,0,8,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step102171 : Forces 13 101 11 [1,2,10,7,0,0,8,0,6,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step168189 : Forces 13 101 12 [1,2,0,7,10,0,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168190 : Forces 13 101 12 [1,2,11,7,10,0,8,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step255485 : Forces 13 101 13 [1,2,0,7,10,11,8,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255486 : Forces 13 101 13 [1,2,12,7,10,11,8,0,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step350055 : Forces 13 101 14 [1,2,0,7,10,11,8,12,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350056 : Forces 13 101 14 [1,2,13,7,10,11,8,12,6,0,4,5] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step350057 : Forces 13 101 14 [1,2,0,7,10,11,8,12,6,13,4,5] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step255487 : Forces 13 101 13 [1,2,0,7,10,11,8,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step350055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255488 : Forces 13 101 13 [1,2,0,7,10,11,8,0,6,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step168191 : Forces 13 101 12 [1,2,0,7,10,11,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255487⟩, True.intro⟩, step255488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168192 : Forces 13 101 12 [1,2,0,7,10,0,8,11,6,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step168193 : Forces 13 101 12 [1,2,0,7,10,0,8,0,6,11,4,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step102172 : Forces 13 101 11 [1,2,0,7,10,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168190⟩, True.intro⟩, True.intro⟩, step168191⟩, True.intro⟩, step168192⟩, True.intro⟩, step168193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168194 : Forces 13 101 12 [1,2,0,7,0,10,8,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168195 : Forces 13 101 12 [1,2,11,7,0,10,8,0,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step168196 : Forces 13 101 12 [1,2,0,7,11,10,8,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step255489 : Forces 13 101 13 [1,2,0,7,0,10,8,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255490 : Forces 13 101 13 [1,2,12,7,0,10,8,11,6,0,4,5] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step255491 : Forces 13 101 13 [1,2,0,7,12,10,8,11,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step255492 : Forces 13 101 13 [1,2,0,7,0,10,8,11,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step168197 : Forces 13 101 12 [1,2,0,7,0,10,8,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step255489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255490⟩, True.intro⟩, step255491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168198 : Forces 13 101 12 [1,2,0,7,0,10,8,0,6,11,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102173 : Forces 13 101 11 [1,2,0,7,0,10,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168195⟩, True.intro⟩, step168196⟩, True.intro⟩, True.intro⟩, step168197⟩, True.intro⟩, step168198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168199 : Forces 13 101 12 [1,2,0,7,0,0,8,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168200 : Forces 13 101 12 [1,2,11,7,0,0,8,10,6,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step168201 : Forces 13 101 12 [1,2,0,7,11,0,8,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255493 : Forces 13 101 13 [1,2,0,7,0,11,8,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255494 : Forces 13 101 13 [1,2,12,7,0,11,8,10,6,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step255495 : Forces 13 101 13 [1,2,0,7,12,11,8,10,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255496 : Forces 13 101 13 [1,2,0,7,0,11,8,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168202 : Forces 13 101 12 [1,2,0,7,0,11,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255494⟩, True.intro⟩, step255495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168203 : Forces 13 101 12 [1,2,0,7,0,0,8,10,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102174 : Forces 13 101 11 [1,2,0,7,0,0,8,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168200⟩, True.intro⟩, step168201⟩, step168202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102175 : Forces 13 101 11 [1,2,0,7,0,0,8,0,6,10,4,5] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step51360 : Forces 13 101 10 [1,2,0,7,0,0,8,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102171⟩, True.intro⟩, step102172⟩, step102173⟩, True.intro⟩, step102174⟩, True.intro⟩, step102175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22974 : Forces 13 101 9 [1,2,0,7,0,0,8,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51360
  decide +kernel

theorem step102176 : Forces 13 101 11 [1,2,0,7,0,0,0,8,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step102177 : Forces 13 101 11 [1,2,10,7,0,0,0,8,6,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step102178 : Forces 13 101 11 [1,2,0,7,10,0,0,8,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168204 : Forces 13 101 12 [1,2,0,7,0,10,0,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168205 : Forces 13 101 12 [1,2,11,7,0,10,0,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step168206 : Forces 13 101 12 [1,2,0,7,11,10,0,8,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step255497 : Forces 13 101 13 [1,2,0,7,0,10,11,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255498 : Forces 13 101 13 [1,2,12,7,0,10,11,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step255499 : Forces 13 101 13 [1,2,0,7,12,10,11,8,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step255500 : Forces 13 101 13 [1,2,0,7,0,10,11,8,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168207 : Forces 13 101 12 [1,2,0,7,0,10,11,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255498⟩, True.intro⟩, step255499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168208 : Forces 13 101 12 [1,2,0,7,0,10,0,8,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102179 : Forces 13 101 11 [1,2,0,7,0,10,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168205⟩, True.intro⟩, step168206⟩, True.intro⟩, step168207⟩, True.intro⟩, True.intro⟩, step168208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168209 : Forces 13 101 12 [1,2,0,7,0,0,10,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168210 : Forces 13 101 12 [1,2,11,7,0,0,10,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step168211 : Forces 13 101 12 [1,2,0,7,11,0,10,8,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255501 : Forces 13 101 13 [1,2,0,7,0,11,10,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255502 : Forces 13 101 13 [1,2,12,7,0,11,10,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350058 : Forces 13 101 14 [1,2,0,7,12,11,10,8,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350059 : Forces 13 101 14 [1,2,13,7,12,11,10,8,6,0,4,5] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step350060 : Forces 13 101 14 [1,2,0,7,12,11,10,8,6,13,4,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step255503 : Forces 13 101 13 [1,2,0,7,12,11,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step350058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255504 : Forces 13 101 13 [1,2,0,7,0,11,10,8,6,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step168212 : Forces 13 101 12 [1,2,0,7,0,11,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255502⟩, True.intro⟩, step255503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168213 : Forces 13 101 12 [1,2,0,7,0,0,10,8,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102180 : Forces 13 101 11 [1,2,0,7,0,0,10,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168210⟩, True.intro⟩, step168211⟩, step168212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102181 : Forces 13 101 11 [1,2,0,7,0,0,0,8,6,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51361 : Forces 13 101 10 [1,2,0,7,0,0,0,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step102176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102177⟩, True.intro⟩, step102178⟩, step102179⟩, step102180⟩, True.intro⟩, True.intro⟩, step102181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22975 : Forces 13 101 9 [1,2,0,7,0,0,0,8,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51361
  decide +kernel

theorem step22976 : Forces 13 101 9 [1,2,0,7,0,0,0,0,6,8,4,5] [] Required := by
  refine priced 9998 [(370,p 0xba689e39482c518828c2),(741,p 0xba689e314824418820c2),(370,p 0xba679e314824418820c2),(1112,p 0x79a294a)] ?_
  decide +kernel

theorem step10663 : Forces 13 101 8 [1,2,0,7,0,0,0,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step22970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22971⟩, True.intro⟩, step22972⟩, step22973⟩, step22974⟩, step22975⟩, True.intro⟩, step22976⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
