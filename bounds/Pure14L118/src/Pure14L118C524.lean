import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33037 : Forces 14 118 11 [1,3,0,0,9,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step33038 : Forces 14 118 11 [1,3,10,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step63000 : Forces 14 118 12 [1,3,0,10,9,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step63001 : Forces 14 118 12 [1,3,11,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109388 : Forces 14 118 13 [1,3,0,10,9,11,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step109389 : Forces 14 118 13 [1,3,12,10,9,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167171 : Forces 14 118 15 [1,3,0,10,9,11,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167172 : Forces 14 118 15 [1,3,14,10,9,11,12,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step167173 : Forces 14 118 15 [1,3,0,10,9,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step167174 : Forces 14 118 15 [1,3,0,10,9,11,12,0,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step148459 : Forces 14 118 14 [1,3,0,10,9,11,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167173⟩, True.intro⟩, step167174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109390 : Forces 14 118 13 [1,3,0,10,9,11,12,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148459
  decide +kernel

theorem step167175 : Forces 14 118 15 [1,3,0,10,9,11,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167176 : Forces 14 118 15 [1,3,14,10,9,11,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182906 : Forces 14 118 17 [1,3,0,10,9,11,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182907 : Forces 14 118 17 [1,3,16,10,9,11,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step182908 : Forces 14 118 17 [1,3,0,10,9,11,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 8 8 13 37 ?_
  decide +kernel

theorem step177136 : Forces 14 118 16 [1,3,0,10,9,11,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167177 : Forces 14 118 15 [1,3,0,10,9,11,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177136
  decide +kernel

theorem step167178 : Forces 14 118 15 [1,3,0,10,9,11,0,12,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step148460 : Forces 14 118 14 [1,3,0,10,9,11,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167177⟩, True.intro⟩, True.intro⟩, step167178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109391 : Forces 14 118 13 [1,3,0,10,9,11,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148460
  decide +kernel

theorem step109392 : Forces 14 118 13 [1,3,0,10,9,11,0,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step63002 : Forces 14 118 12 [1,3,0,10,9,11,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109390⟩, step109391⟩, True.intro⟩, step109392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109393 : Forces 14 118 13 [1,3,0,10,9,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109394 : Forces 14 118 13 [1,3,12,10,9,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167179 : Forces 14 118 15 [1,3,0,10,9,12,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167180 : Forces 14 118 15 [1,3,14,10,9,12,11,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step167181 : Forces 14 118 15 [1,3,0,10,9,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167182 : Forces 14 118 15 [1,3,0,10,9,12,11,0,6,14,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step148461 : Forces 14 118 14 [1,3,0,10,9,12,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167181⟩, True.intro⟩, step167182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109395 : Forces 14 118 13 [1,3,0,10,9,12,11,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148461
  decide +kernel

theorem step167183 : Forces 14 118 15 [1,3,0,10,9,0,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167184 : Forces 14 118 15 [1,3,14,10,9,0,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step167185 : Forces 14 118 15 [1,3,0,10,9,14,11,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step167186 : Forces 14 118 15 [1,3,0,10,9,0,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148462 : Forces 14 118 14 [1,3,0,10,9,0,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167184⟩, True.intro⟩, True.intro⟩, step167185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109396 : Forces 14 118 13 [1,3,0,10,9,0,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148462
  decide +kernel

theorem step109397 : Forces 14 118 13 [1,3,0,10,9,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step63003 : Forces 14 118 12 [1,3,0,10,9,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109394⟩, True.intro⟩, True.intro⟩, step109395⟩, True.intro⟩, step109396⟩, True.intro⟩, step109397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109398 : Forces 14 118 13 [1,3,0,10,9,0,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109399 : Forces 14 118 13 [1,3,12,10,9,0,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167187 : Forces 14 118 15 [1,3,0,10,9,12,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167188 : Forces 14 118 15 [1,3,14,10,9,12,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167189 : Forces 14 118 15 [1,3,0,10,9,12,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167190 : Forces 14 118 15 [1,3,0,10,9,12,0,11,6,14,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step148463 : Forces 14 118 14 [1,3,0,10,9,12,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167189⟩, True.intro⟩, True.intro⟩, step167190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109400 : Forces 14 118 13 [1,3,0,10,9,12,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148463
  decide +kernel

theorem step167191 : Forces 14 118 15 [1,3,0,10,9,0,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167192 : Forces 14 118 15 [1,3,14,10,9,0,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167193 : Forces 14 118 15 [1,3,0,10,9,14,12,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step167194 : Forces 14 118 15 [1,3,0,10,9,0,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148464 : Forces 14 118 14 [1,3,0,10,9,0,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167192⟩, True.intro⟩, True.intro⟩, step167193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109401 : Forces 14 118 13 [1,3,0,10,9,0,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148464
  decide +kernel

theorem step109402 : Forces 14 118 13 [1,3,0,10,9,0,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step63004 : Forces 14 118 12 [1,3,0,10,9,0,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109399⟩, True.intro⟩, True.intro⟩, step109400⟩, step109401⟩, True.intro⟩, True.intro⟩, step109402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63005 : Forces 14 118 12 [1,3,0,10,9,0,0,0,6,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step33039 : Forces 14 118 11 [1,3,0,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63001⟩, True.intro⟩, True.intro⟩, step63002⟩, step63003⟩, step63004⟩, True.intro⟩, step63005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63006 : Forces 14 118 12 [1,3,0,0,9,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step63007 : Forces 14 118 12 [1,3,11,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109403 : Forces 14 118 13 [1,3,0,11,9,10,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step109404 : Forces 14 118 13 [1,3,12,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167195 : Forces 14 118 15 [1,3,0,11,9,10,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step167196 : Forces 14 118 15 [1,3,14,11,9,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step167197 : Forces 14 118 15 [1,3,0,11,9,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step167198 : Forces 14 118 15 [1,3,0,11,9,10,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step148465 : Forces 14 118 14 [1,3,0,11,9,10,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167197⟩, True.intro⟩, step167198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109405 : Forces 14 118 13 [1,3,0,11,9,10,12,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148465
  decide +kernel

theorem step167199 : Forces 14 118 15 [1,3,0,11,9,10,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167200 : Forces 14 118 15 [1,3,14,11,9,10,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182909 : Forces 14 118 17 [1,3,0,11,9,10,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182910 : Forces 14 118 17 [1,3,16,11,9,10,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step182911 : Forces 14 118 17 [1,3,0,11,9,10,14,12,6,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step177137 : Forces 14 118 16 [1,3,0,11,9,10,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167201 : Forces 14 118 15 [1,3,0,11,9,10,14,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177137
  decide +kernel

theorem step167202 : Forces 14 118 15 [1,3,0,11,9,10,0,12,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step148466 : Forces 14 118 14 [1,3,0,11,9,10,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167201⟩, True.intro⟩, True.intro⟩, step167202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109406 : Forces 14 118 13 [1,3,0,11,9,10,0,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148466
  decide +kernel

theorem step109407 : Forces 14 118 13 [1,3,0,11,9,10,0,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step63008 : Forces 14 118 12 [1,3,0,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109405⟩, step109406⟩, True.intro⟩, step109407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109408 : Forces 14 118 13 [1,3,0,0,9,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109409 : Forces 14 118 13 [1,3,12,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109410 : Forces 14 118 13 [1,3,0,12,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step167203 : Forces 14 118 15 [1,3,0,0,9,10,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167204 : Forces 14 118 15 [1,3,14,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step167205 : Forces 14 118 15 [1,3,0,14,9,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step167206 : Forces 14 118 15 [1,3,0,0,9,10,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148467 : Forces 14 118 14 [1,3,0,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167204⟩, step167205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109411 : Forces 14 118 13 [1,3,0,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148467
  decide +kernel

theorem step109412 : Forces 14 118 13 [1,3,0,0,9,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step63009 : Forces 14 118 12 [1,3,0,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109409⟩, step109410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109411⟩, True.intro⟩, step109412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109413 : Forces 14 118 13 [1,3,0,0,9,10,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109414 : Forces 14 118 13 [1,3,12,0,9,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167207 : Forces 14 118 15 [1,3,0,12,9,10,0,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167208 : Forces 14 118 15 [1,3,14,12,9,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167209 : Forces 14 118 15 [1,3,0,12,9,10,14,11,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step167210 : Forces 14 118 15 [1,3,0,12,9,10,0,11,6,14,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step148468 : Forces 14 118 14 [1,3,0,12,9,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167209⟩, True.intro⟩, True.intro⟩, step167210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109415 : Forces 14 118 13 [1,3,0,12,9,10,0,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148468
  decide +kernel

theorem step167211 : Forces 14 118 15 [1,3,0,0,9,10,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167212 : Forces 14 118 15 [1,3,14,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step167213 : Forces 14 118 15 [1,3,0,14,9,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step167214 : Forces 14 118 15 [1,3,0,0,9,10,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step148469 : Forces 14 118 14 [1,3,0,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167212⟩, step167213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109416 : Forces 14 118 13 [1,3,0,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148469
  decide +kernel

theorem step109417 : Forces 14 118 13 [1,3,0,0,9,10,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step63010 : Forces 14 118 12 [1,3,0,0,9,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109414⟩, step109415⟩, True.intro⟩, True.intro⟩, step109416⟩, True.intro⟩, True.intro⟩, step109417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63011 : Forces 14 118 12 [1,3,0,0,9,10,0,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step33040 : Forces 14 118 11 [1,3,0,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63007⟩, step63008⟩, True.intro⟩, True.intro⟩, step63009⟩, step63010⟩, True.intro⟩, step63011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63012 : Forces 14 118 12 [1,3,0,0,9,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63013 : Forces 14 118 12 [1,3,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109418 : Forces 14 118 13 [1,3,0,11,9,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109419 : Forces 14 118 13 [1,3,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167215 : Forces 14 118 15 [1,3,0,11,9,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step182912 : Forces 14 118 17 [1,3,14,11,9,12,10,0,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step182913 : Forces 14 118 17 [1,3,14,11,9,12,10,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step182914 : Forces 14 118 17 [1,3,14,11,9,12,10,0,6,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step177138 : Forces 14 118 16 [1,3,14,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182913⟩, True.intro⟩, step182914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167216 : Forces 14 118 15 [1,3,14,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177138
  decide +kernel

theorem step167217 : Forces 14 118 15 [1,3,0,11,9,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step167218 : Forces 14 118 15 [1,3,0,11,9,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step148470 : Forces 14 118 14 [1,3,0,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167217⟩, True.intro⟩, step167218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109420 : Forces 14 118 13 [1,3,0,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148470
  decide +kernel

theorem step167219 : Forces 14 118 15 [1,3,0,11,9,0,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167220 : Forces 14 118 15 [1,3,14,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182915 : Forces 14 118 17 [1,3,0,11,9,14,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182916 : Forces 14 118 17 [1,3,16,11,9,14,10,12,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 36 ?_
  decide +kernel

theorem step182917 : Forces 14 118 17 [1,3,0,11,9,14,10,12,6,16,8,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step177139 : Forces 14 118 16 [1,3,0,11,9,14,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167221 : Forces 14 118 15 [1,3,0,11,9,14,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177139
  decide +kernel

theorem step167222 : Forces 14 118 15 [1,3,0,11,9,0,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148471 : Forces 14 118 14 [1,3,0,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167220⟩, True.intro⟩, True.intro⟩, step167221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109421 : Forces 14 118 13 [1,3,0,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148471
  decide +kernel

theorem step109422 : Forces 14 118 13 [1,3,0,11,9,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step63014 : Forces 14 118 12 [1,3,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109419⟩, True.intro⟩, True.intro⟩, step109420⟩, True.intro⟩, step109421⟩, True.intro⟩, step109422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109423 : Forces 14 118 13 [1,3,0,0,9,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109424 : Forces 14 118 13 [1,3,12,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109425 : Forces 14 118 13 [1,3,0,12,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step167223 : Forces 14 118 15 [1,3,0,0,9,11,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167224 : Forces 14 118 15 [1,3,14,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182918 : Forces 14 118 17 [1,3,0,14,9,11,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182919 : Forces 14 118 17 [1,3,16,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182920 : Forces 14 118 17 [1,3,0,14,9,11,10,12,6,16,8,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step177140 : Forces 14 118 16 [1,3,0,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step182918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167225 : Forces 14 118 15 [1,3,0,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177140
  decide +kernel

theorem step167226 : Forces 14 118 15 [1,3,0,0,9,11,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148472 : Forces 14 118 14 [1,3,0,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167224⟩, step167225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109426 : Forces 14 118 13 [1,3,0,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148472
  decide +kernel

theorem step109427 : Forces 14 118 13 [1,3,0,0,9,11,10,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step63015 : Forces 14 118 12 [1,3,0,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109424⟩, step109425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109426⟩, True.intro⟩, step109427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109428 : Forces 14 118 13 [1,3,0,0,9,0,10,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step109429 : Forces 14 118 13 [1,3,12,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109430 : Forces 14 118 13 [1,3,0,12,9,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step109431 : Forces 14 118 13 [1,3,0,0,9,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109432 : Forces 14 118 13 [1,3,0,0,9,0,10,11,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step63016 : Forces 14 118 12 [1,3,0,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109429⟩, step109430⟩, True.intro⟩, step109431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63017 : Forces 14 118 12 [1,3,0,0,9,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33041 : Forces 14 118 11 [1,3,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63013⟩, step63014⟩, True.intro⟩, step63015⟩, True.intro⟩, step63016⟩, True.intro⟩, step63017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63018 : Forces 14 118 12 [1,3,0,0,9,0,0,10,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step63019 : Forces 14 118 12 [1,3,11,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step109433 : Forces 14 118 13 [1,3,0,11,9,0,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step109434 : Forces 14 118 13 [1,3,12,11,9,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167227 : Forces 14 118 15 [1,3,0,11,9,12,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167228 : Forces 14 118 15 [1,3,14,11,9,12,0,10,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step185634 : Forces 14 118 18 [1,3,0,11,9,12,14,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185635 : Forces 14 118 18 [1,3,17,11,9,12,14,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step185636 : Forces 14 118 18 [1,3,0,11,9,12,14,10,6,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182921 : Forces 14 118 17 [1,3,0,11,9,12,14,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177141 : Forces 14 118 16 [1,3,0,11,9,12,14,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182921
  decide +kernel

theorem step167229 : Forces 14 118 15 [1,3,0,11,9,12,14,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177141
  decide +kernel

theorem step167230 : Forces 14 118 15 [1,3,0,11,9,12,0,10,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step148473 : Forces 14 118 14 [1,3,0,11,9,12,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167229⟩, True.intro⟩, True.intro⟩, step167230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109435 : Forces 14 118 13 [1,3,0,11,9,12,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148473
  decide +kernel

theorem step167231 : Forces 14 118 15 [1,3,0,11,9,0,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step167232 : Forces 14 118 15 [1,3,14,11,9,0,12,10,6,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step185637 : Forces 14 118 18 [1,3,0,11,9,14,12,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185638 : Forces 14 118 18 [1,3,17,11,9,14,12,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step185639 : Forces 14 118 18 [1,3,0,11,9,14,12,10,6,17,8,5,2] [] Required := by
  refine collision 5 8 8 12 36 ?_
  decide +kernel

theorem step182922 : Forces 14 118 17 [1,3,0,11,9,14,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177142 : Forces 14 118 16 [1,3,0,11,9,14,12,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182922
  decide +kernel

theorem step167233 : Forces 14 118 15 [1,3,0,11,9,14,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177142
  decide +kernel

theorem step167234 : Forces 14 118 15 [1,3,0,11,9,0,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148474 : Forces 14 118 14 [1,3,0,11,9,0,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167232⟩, True.intro⟩, True.intro⟩, step167233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109436 : Forces 14 118 13 [1,3,0,11,9,0,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148474
  decide +kernel

theorem step109437 : Forces 14 118 13 [1,3,0,11,9,0,0,10,6,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step63020 : Forces 14 118 12 [1,3,0,11,9,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109434⟩, True.intro⟩, True.intro⟩, step109435⟩, step109436⟩, True.intro⟩, True.intro⟩, step109437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109438 : Forces 14 118 13 [1,3,0,0,9,11,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step109439 : Forces 14 118 13 [1,3,12,0,9,11,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step167235 : Forces 14 118 15 [1,3,0,12,9,11,0,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step167236 : Forces 14 118 15 [1,3,14,12,9,11,0,10,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step185640 : Forces 14 118 18 [1,3,0,12,9,11,14,10,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185641 : Forces 14 118 18 [1,3,17,12,9,11,14,10,6,0,8,5,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step185642 : Forces 14 118 18 [1,3,0,12,9,11,14,10,6,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182923 : Forces 14 118 17 [1,3,0,12,9,11,14,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step185640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177143 : Forces 14 118 16 [1,3,0,12,9,11,14,10,6,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182923
  decide +kernel

theorem step167237 : Forces 14 118 15 [1,3,0,12,9,11,14,10,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step177143
  decide +kernel

theorem step167238 : Forces 14 118 15 [1,3,0,12,9,11,0,10,6,14,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step148475 : Forces 14 118 14 [1,3,0,12,9,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167237⟩, True.intro⟩, True.intro⟩, step167238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109440 : Forces 14 118 13 [1,3,0,12,9,11,0,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148475
  decide +kernel

theorem step167239 : Forces 14 118 15 [1,3,0,0,9,11,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step167240 : Forces 14 118 15 [1,3,14,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine priced 5 [(2,p 0xb5282108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step167241 : Forces 14 118 15 [1,3,0,14,9,11,12,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step167242 : Forces 14 118 15 [1,3,0,0,9,11,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step148476 : Forces 14 118 14 [1,3,0,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step167239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167240⟩, step167241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109441 : Forces 14 118 13 [1,3,0,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step148476
  decide +kernel

theorem step109442 : Forces 14 118 13 [1,3,0,0,9,11,0,10,6,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step63021 : Forces 14 118 12 [1,3,0,0,9,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109439⟩, step109440⟩, True.intro⟩, True.intro⟩, step109441⟩, True.intro⟩, True.intro⟩, step109442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109443 : Forces 14 118 13 [1,3,0,0,9,0,11,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step109444 : Forces 14 118 13 [1,3,12,0,9,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step109445 : Forces 14 118 13 [1,3,0,12,9,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step109446 : Forces 14 118 13 [1,3,0,0,9,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step109447 : Forces 14 118 13 [1,3,0,0,9,0,11,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step63022 : Forces 14 118 12 [1,3,0,0,9,0,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step109443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109444⟩, step109445⟩, True.intro⟩, step109446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63023 : Forces 14 118 12 [1,3,0,0,9,0,0,10,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step33042 : Forces 14 118 11 [1,3,0,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step63018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63019⟩, step63020⟩, True.intro⟩, step63021⟩, step63022⟩, True.intro⟩, True.intro⟩, step63023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33043 : Forces 14 118 11 [1,3,0,0,9,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step17587 : Forces 14 118 10 [1,3,0,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step33037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33038⟩, step33039⟩, True.intro⟩, step33040⟩, step33041⟩, step33042⟩, True.intro⟩, step33043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
