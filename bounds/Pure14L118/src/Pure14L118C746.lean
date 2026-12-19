import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10638 : Forces 14 118 9 [1,0,4,0,7,0,6,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37273 : Forces 14 118 11 [1,8,4,0,7,0,6,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step37274 : Forces 14 118 11 [1,8,4,10,7,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step37275 : Forces 14 118 11 [1,8,4,0,7,10,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(444,p 0x6db6d5290712830941478e41862083102),(223,p 0x6db555250710830841468c41852082902),(1555,p 0x6d54c84202108),(2445,p 0xaa64210)] ?_
  decide +kernel

theorem step70182 : Forces 14 118 12 [1,8,4,0,7,0,6,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step70183 : Forces 14 118 12 [1,8,4,11,7,0,6,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step70184 : Forces 14 118 12 [1,8,4,0,7,11,6,10,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d5292814938949868c41852082902),(1,p 0xdb6a94940949c68a41842082102),(1,p 0x1b5552528162106),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step169257 : Forces 14 118 15 [1,8,4,0,7,0,6,10,11,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169258 : Forces 14 118 15 [1,8,4,14,7,0,6,10,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step169259 : Forces 14 118 15 [1,8,4,0,7,14,6,10,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178316 : Forces 14 118 16 [1,8,4,0,7,0,6,10,11,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178317 : Forces 14 118 16 [1,8,4,15,7,0,6,10,11,14,0,3,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step178318 : Forces 14 118 16 [1,8,4,0,7,15,6,10,11,14,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step178319 : Forces 14 118 16 [1,8,4,0,7,0,6,10,11,14,15,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step169260 : Forces 14 118 15 [1,8,4,0,7,0,6,10,11,14,0,3,2] [] Required := by
  refine splitGap ?_ step178316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178317⟩, True.intro⟩, step178318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169261 : Forces 14 118 15 [1,8,4,0,7,0,6,10,11,0,14,3,2] [] Required := by
  refine priced 5 [(1,p 0x14a50f18c5122106),(1,p 0x529418c6122106),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step151947 : Forces 14 118 14 [1,8,4,0,7,0,6,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step169257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169258⟩, True.intro⟩, step169259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169260⟩, step169261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116644 : Forces 14 118 13 [1,8,4,0,7,0,6,10,11,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151947
  decide +kernel

theorem step70185 : Forces 14 118 12 [1,8,4,0,7,0,6,10,11,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116644
  decide +kernel

theorem step70186 : Forces 14 118 12 [1,8,4,0,7,0,6,10,0,11,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step70187 : Forces 14 118 12 [1,8,4,0,7,0,6,10,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step37276 : Forces 14 118 11 [1,8,4,0,7,0,6,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step70182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70183⟩, True.intro⟩, step70184⟩, True.intro⟩, True.intro⟩, step70185⟩, step70186⟩, step70187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70188 : Forces 14 118 12 [1,8,4,0,7,0,6,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70189 : Forces 14 118 12 [1,8,4,11,7,0,6,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70190 : Forces 14 118 12 [1,8,4,0,7,11,6,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x36a94a4932107162106),(3334,p 0x5294)] ?_
  decide +kernel

theorem step169262 : Forces 14 118 15 [1,8,4,0,7,0,6,11,10,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step169263 : Forces 14 118 15 [1,8,4,14,7,0,6,11,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step169264 : Forces 14 118 15 [1,8,4,0,7,14,6,11,10,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step178320 : Forces 14 118 16 [1,8,4,0,7,0,6,11,10,14,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178321 : Forces 14 118 16 [1,8,4,15,7,0,6,11,10,14,0,3,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step178322 : Forces 14 118 16 [1,8,4,0,7,15,6,11,10,14,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step183682 : Forces 14 118 17 [1,8,4,0,7,0,6,11,10,14,15,3,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183683 : Forces 14 118 17 [1,8,4,16,7,0,6,11,10,14,15,3,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step183684 : Forces 14 118 17 [1,8,4,0,7,16,6,11,10,14,15,3,2] [] Required := by
  refine collision 4 7 9 11 29 ?_
  decide +kernel

theorem step178323 : Forces 14 118 16 [1,8,4,0,7,0,6,11,10,14,15,3,2] [] Required := by
  refine splitGap ?_ step183682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183683⟩, True.intro⟩, step183684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169265 : Forces 14 118 15 [1,8,4,0,7,0,6,11,10,14,0,3,2] [] Required := by
  refine splitGap ?_ step178320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178321⟩, True.intro⟩, step178322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169266 : Forces 14 118 15 [1,8,4,0,7,0,6,11,10,0,14,3,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step151948 : Forces 14 118 14 [1,8,4,0,7,0,6,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step169262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169263⟩, True.intro⟩, step169264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169265⟩, step169266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116645 : Forces 14 118 13 [1,8,4,0,7,0,6,11,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151948
  decide +kernel

theorem step70191 : Forces 14 118 12 [1,8,4,0,7,0,6,11,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116645
  decide +kernel

theorem step169267 : Forces 14 118 15 [1,8,4,0,7,0,6,0,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step169268 : Forces 14 118 15 [1,8,4,14,7,0,6,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step169269 : Forces 14 118 15 [1,8,4,0,7,14,6,0,10,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step178324 : Forces 14 118 16 [1,8,4,0,7,0,6,14,10,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178325 : Forces 14 118 16 [1,8,4,15,7,0,6,14,10,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step178326 : Forces 14 118 16 [1,8,4,0,7,15,6,14,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step178327 : Forces 14 118 16 [1,8,4,0,7,0,6,14,10,11,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169270 : Forces 14 118 15 [1,8,4,0,7,0,6,14,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step178324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178325⟩, True.intro⟩, step178326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169271 : Forces 14 118 15 [1,8,4,0,7,0,6,0,10,11,14,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step151949 : Forces 14 118 14 [1,8,4,0,7,0,6,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step169267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169268⟩, True.intro⟩, step169269⟩, True.intro⟩, step169270⟩, True.intro⟩, True.intro⟩, step169271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116646 : Forces 14 118 13 [1,8,4,0,7,0,6,0,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151949
  decide +kernel

theorem step70192 : Forces 14 118 12 [1,8,4,0,7,0,6,0,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116646
  decide +kernel

theorem step70193 : Forces 14 118 12 [1,8,4,0,7,0,6,0,10,0,11,3,2] [] Required := by
  refine priced 9998 [(333,p 0x1b35492a4a0e44731458a41852082902),(667,p 0x172949264a0e3c731458a41852082902),(333,p 0x172949264a0e3c731458a41842082102),(4000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step37277 : Forces 14 118 11 [1,8,4,0,7,0,6,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step70188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70189⟩, True.intro⟩, step70190⟩, True.intro⟩, step70191⟩, True.intro⟩, step70192⟩, step70193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70194 : Forces 14 118 12 [1,8,4,0,7,0,6,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70195 : Forces 14 118 12 [1,8,4,11,7,0,6,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step70196 : Forces 14 118 12 [1,8,4,0,7,11,6,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a990838841858a41842082102),(3333,p 0x264210),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step70197 : Forces 14 118 12 [1,8,4,0,7,0,6,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44731458a41842082102),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step169272 : Forces 14 118 15 [1,8,4,0,7,0,6,0,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step169273 : Forces 14 118 15 [1,8,4,14,7,0,6,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step169274 : Forces 14 118 15 [1,8,4,0,7,14,6,0,11,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step178328 : Forces 14 118 16 [1,8,4,0,7,0,6,14,11,10,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step178329 : Forces 14 118 16 [1,8,4,15,7,0,6,14,11,10,0,3,2] [] Required := by
  refine collision 0 5 7 10 35 ?_
  decide +kernel

theorem step178330 : Forces 14 118 16 [1,8,4,0,7,15,6,14,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step178331 : Forces 14 118 16 [1,8,4,0,7,0,6,14,11,10,15,3,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step169275 : Forces 14 118 15 [1,8,4,0,7,0,6,14,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step178328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178329⟩, True.intro⟩, step178330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169276 : Forces 14 118 15 [1,8,4,0,7,0,6,0,11,10,14,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step151950 : Forces 14 118 14 [1,8,4,0,7,0,6,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step169272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169273⟩, True.intro⟩, step169274⟩, True.intro⟩, step169275⟩, True.intro⟩, True.intro⟩, step169276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116647 : Forces 14 118 13 [1,8,4,0,7,0,6,0,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step151950
  decide +kernel

theorem step70198 : Forces 14 118 12 [1,8,4,0,7,0,6,0,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step116647
  decide +kernel

theorem step70199 : Forces 14 118 12 [1,8,4,0,7,0,6,0,0,10,11,3,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e1cc6122106)] ?_
  decide +kernel

theorem step37278 : Forces 14 118 11 [1,8,4,0,7,0,6,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step70194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70195⟩, True.intro⟩, step70196⟩, True.intro⟩, step70197⟩, step70198⟩, True.intro⟩, step70199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37279 : Forces 14 118 11 [1,8,4,0,7,0,6,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step20031 : Forces 14 118 10 [1,8,4,0,7,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37274⟩, True.intro⟩, step37275⟩, True.intro⟩, step37276⟩, step37277⟩, step37278⟩, step37279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10639 : Forces 14 118 9 [1,8,4,0,7,0,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20031
  decide +kernel

theorem step10640 : Forces 14 118 9 [1,0,4,8,7,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10641 : Forces 14 118 9 [1,0,4,0,7,8,6,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step20032 : Forces 14 118 10 [1,0,4,0,7,0,6,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20033 : Forces 14 118 10 [1,9,4,0,7,0,6,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step20034 : Forces 14 118 10 [1,0,4,9,7,0,6,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20035 : Forces 14 118 10 [1,0,4,0,7,9,6,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20036 : Forces 14 118 10 [1,0,4,0,7,0,6,8,9,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db354914a40a51c992628d1483162882),(834,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20037 : Forces 14 118 10 [1,0,4,0,7,0,6,8,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20038 : Forces 14 118 10 [1,0,4,0,7,0,6,8,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step10642 : Forces 14 118 9 [1,0,4,0,7,0,6,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20033⟩, True.intro⟩, step20034⟩, True.intro⟩, step20035⟩, True.intro⟩, True.intro⟩, step20036⟩, step20037⟩, step20038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20039 : Forces 14 118 10 [1,0,4,0,7,0,6,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70200 : Forces 14 118 12 [1,9,4,0,7,0,6,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step70201 : Forces 14 118 12 [1,9,4,11,7,0,6,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step70202 : Forces 14 118 12 [1,9,4,0,7,11,6,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x36d9aa495290712830841478c41852082902),(1333,p 0x36a94a4932107122106)] ?_
  decide +kernel

theorem step116648 : Forces 14 118 13 [1,9,4,0,7,0,6,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step116649 : Forces 14 118 13 [1,9,4,12,7,0,6,11,8,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step116650 : Forces 14 118 13 [1,9,4,0,7,12,6,11,8,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step116651 : Forces 14 118 13 [1,9,4,0,7,0,6,11,8,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116652 : Forces 14 118 13 [1,9,4,0,7,0,6,11,8,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70203 : Forces 14 118 12 [1,9,4,0,7,0,6,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step116648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116649⟩, True.intro⟩, step116650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116651⟩, step116652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116653 : Forces 14 118 13 [1,9,4,0,7,0,6,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step116654 : Forces 14 118 13 [1,9,4,12,7,0,6,0,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116655 : Forces 14 118 13 [1,9,4,0,7,12,6,0,8,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116656 : Forces 14 118 13 [1,9,4,0,7,0,6,12,8,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116657 : Forces 14 118 13 [1,9,4,0,7,0,6,0,8,11,12,3,2] [] Required := by
  refine priced 5000 [(769,p 0x264a0e44731458a41842082102),(385,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step70204 : Forces 14 118 12 [1,9,4,0,7,0,6,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step116653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116654⟩, True.intro⟩, step116655⟩, True.intro⟩, step116656⟩, True.intro⟩, True.intro⟩, step116657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70205 : Forces 14 118 12 [1,9,4,0,7,0,6,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37280 : Forces 14 118 11 [1,9,4,0,7,0,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step70200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70201⟩, True.intro⟩, step70202⟩, True.intro⟩, step70203⟩, True.intro⟩, step70204⟩, step70205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20040 : Forces 14 118 10 [1,9,4,0,7,0,6,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37280
  decide +kernel

theorem step20041 : Forces 14 118 10 [1,0,4,9,7,0,6,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20042 : Forces 14 118 10 [1,0,4,0,7,9,6,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step20043 : Forces 14 118 10 [1,0,4,0,7,0,6,9,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db354914a40a51c992628d1483162882),(834,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20044 : Forces 14 118 10 [1,0,4,0,7,0,6,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step20045 : Forces 14 118 10 [1,0,4,0,7,0,6,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10643 : Forces 14 118 9 [1,0,4,0,7,0,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20040⟩, True.intro⟩, step20041⟩, True.intro⟩, step20042⟩, True.intro⟩, step20043⟩, True.intro⟩, step20044⟩, step20045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20046 : Forces 14 118 10 [1,0,4,0,7,0,6,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step70206 : Forces 14 118 12 [1,9,4,0,7,0,6,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step70207 : Forces 14 118 12 [1,9,4,11,7,0,6,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step116658 : Forces 14 118 13 [1,9,4,0,7,11,6,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step116659 : Forces 14 118 13 [1,9,4,12,7,11,6,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step116660 : Forces 14 118 13 [1,9,4,0,7,11,6,12,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step178332 : Forces 14 118 16 [1,9,4,0,7,11,6,0,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step178333 : Forces 14 118 16 [1,9,4,15,7,11,6,0,12,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step183685 : Forces 14 118 17 [1,9,4,0,7,11,6,15,12,8,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183686 : Forces 14 118 17 [1,9,4,16,7,11,6,15,12,8,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step183687 : Forces 14 118 17 [1,9,4,0,7,11,6,15,12,8,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178334 : Forces 14 118 16 [1,9,4,0,7,11,6,15,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step183685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178335 : Forces 14 118 16 [1,9,4,0,7,11,6,0,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step169277 : Forces 14 118 15 [1,9,4,0,7,11,6,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step178332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178334⟩, True.intro⟩, True.intro⟩, step178335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151951 : Forces 14 118 14 [1,9,4,0,7,11,6,0,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step169277
  decide +kernel

theorem step116661 : Forces 14 118 13 [1,9,4,0,7,11,6,0,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step151951
  decide +kernel

theorem step116662 : Forces 14 118 13 [1,9,4,0,7,11,6,0,0,8,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step70208 : Forces 14 118 12 [1,9,4,0,7,11,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116660⟩, step116661⟩, True.intro⟩, step116662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116663 : Forces 14 118 13 [1,9,4,0,7,0,6,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step116664 : Forces 14 118 13 [1,9,4,12,7,0,6,11,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step116665 : Forces 14 118 13 [1,9,4,0,7,12,6,11,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c58a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step116666 : Forces 14 118 13 [1,9,4,0,7,0,6,11,12,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116667 : Forces 14 118 13 [1,9,4,0,7,0,6,11,0,8,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step70209 : Forces 14 118 12 [1,9,4,0,7,0,6,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step116663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116664⟩, True.intro⟩, step116665⟩, True.intro⟩, True.intro⟩, step116666⟩, True.intro⟩, step116667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116668 : Forces 14 118 13 [1,9,4,0,7,0,6,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step116669 : Forces 14 118 13 [1,9,4,12,7,0,6,0,11,8,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step116670 : Forces 14 118 13 [1,9,4,0,7,12,6,0,11,8,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step116671 : Forces 14 118 13 [1,9,4,0,7,0,6,12,11,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step116672 : Forces 14 118 13 [1,9,4,0,7,0,6,0,11,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step70210 : Forces 14 118 12 [1,9,4,0,7,0,6,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step116668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116669⟩, True.intro⟩, step116670⟩, True.intro⟩, step116671⟩, True.intro⟩, True.intro⟩, step116672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70211 : Forces 14 118 12 [1,9,4,0,7,0,6,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step37281 : Forces 14 118 11 [1,9,4,0,7,0,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70207⟩, True.intro⟩, step70208⟩, True.intro⟩, step70209⟩, step70210⟩, True.intro⟩, step70211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20047 : Forces 14 118 10 [1,9,4,0,7,0,6,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37281
  decide +kernel

theorem step20048 : Forces 14 118 10 [1,0,4,9,7,0,6,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20049 : Forces 14 118 10 [1,0,4,0,7,9,6,0,0,8,0,3,2] [] Required := by
  refine priced 100 [(3,p 0x6cd5a8daa520e250612828f1883162882),(5,p 0x6cd5a8daa520e250610828f1883162882),(4,p 0x366ad4553210710830b10830e1882),(4,p 0x5ad64d121070e1882),(1,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20050 : Forces 14 118 10 [1,0,4,0,7,0,6,9,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940a49c890628b1483122082)] ?_
  decide +kernel

theorem step20051 : Forces 14 118 10 [1,0,4,0,7,0,6,0,9,8,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step20052 : Forces 14 118 10 [1,0,4,0,7,0,6,0,0,8,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step10644 : Forces 14 118 9 [1,0,4,0,7,0,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20047⟩, True.intro⟩, step20048⟩, True.intro⟩, step20049⟩, True.intro⟩, step20050⟩, step20051⟩, True.intro⟩, step20052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10645 : Forces 14 118 9 [1,0,4,0,7,0,6,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db5ca41c990628f1883162882),(681,p 0x6d54c941c78e628b14830e1882),(682,p 0x5d34c841c78c628b10830e1882),(227,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step4566 : Forces 14 118 8 [1,0,4,0,7,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10639⟩, True.intro⟩, step10640⟩, True.intro⟩, step10641⟩, True.intro⟩, step10642⟩, step10643⟩, step10644⟩, step10645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10646 : Forces 14 118 9 [1,0,4,0,0,7,6,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f1883162882),(2,p 0x1b6d554941c420c3cd1083122082),(2,p 0x36aa6990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10647 : Forces 14 118 9 [1,8,4,0,0,7,6,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step10648 : Forces 14 118 9 [1,0,4,8,0,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0xdb6daa520e25062239481ca3162882),(357,p 0xdb6baa4a0e25061e394818a3122082),(893,p 0x6db555250710830f18a4122082),(89,p 0x6d5553250710830d14a4122082),(89,p 0xdaaa90840d14a4122082)] ?_
  decide +kernel

theorem step10649 : Forces 14 118 9 [1,0,4,0,8,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step10650 : Forces 14 118 9 [1,0,4,0,0,7,6,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1071,p 0xdb6a94940a49c4a4c44d1483122082),(358,p 0x6db54a4a04a4e3cd1083122082),(357,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step20053 : Forces 14 118 10 [1,0,4,0,0,7,6,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20054 : Forces 14 118 10 [1,9,4,0,0,7,6,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step20055 : Forces 14 118 10 [1,0,4,9,0,7,6,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step20056 : Forces 14 118 10 [1,0,4,0,9,7,6,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250610828f1883162882),(278,p 0x1b54a524990838b10830e1882),(556,p 0x36a94a49321070e1882)] ?_
  decide +kernel

theorem step20057 : Forces 14 118 10 [1,0,4,0,0,7,6,9,8,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step20058 : Forces 14 118 10 [1,0,4,0,0,7,6,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20059 : Forces 14 118 10 [1,0,4,0,0,7,6,0,8,0,9,3,2] [] Required := by
  refine priced 40 [(2,p 0x366a9254941c4a0c44f1883122082),(2,p 0x366a9254941c4a0c3cd1483122082),(3,p 0x294a26420e3c910830e1882),(1,p 0xa52842102c910830e1882)] ?_
  decide +kernel

theorem step10651 : Forces 14 118 9 [1,0,4,0,0,7,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20054⟩, True.intro⟩, step20055⟩, step20056⟩, True.intro⟩, True.intro⟩, step20057⟩, True.intro⟩, step20058⟩, step20059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20060 : Forces 14 118 10 [1,0,4,0,0,7,6,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20061 : Forces 14 118 10 [1,9,4,0,0,7,6,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step20062 : Forces 14 118 10 [1,0,4,9,0,7,6,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step20063 : Forces 14 118 10 [1,0,4,0,9,7,6,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(147,p 0x6cd5a8db2520e290612828f1c831a3082),(441,p 0x6cd5a8dae520e290612828f1c831a3082),(588,p 0x366ad4553210710830b10830e1882),(442,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step20064 : Forces 14 118 10 [1,0,4,0,0,7,6,9,0,8,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20065 : Forces 14 118 10 [1,0,4,0,0,7,6,0,9,8,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20066 : Forces 14 118 10 [1,0,4,0,0,7,6,0,0,8,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c4a0c44f1483162882),(357,p 0x154c941c420c3cb1083122082),(358,p 0x154c941c420c3cb10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step10652 : Forces 14 118 9 [1,0,4,0,0,7,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20061⟩, True.intro⟩, step20062⟩, step20063⟩, True.intro⟩, True.intro⟩, step20064⟩, step20065⟩, True.intro⟩, step20066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10653 : Forces 14 118 9 [1,0,4,0,0,7,6,0,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step4567 : Forces 14 118 8 [1,0,4,0,0,7,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10647⟩, True.intro⟩, step10648⟩, step10649⟩, True.intro⟩, True.intro⟩, step10650⟩, step10651⟩, step10652⟩, step10653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4568 : Forces 14 118 8 [1,0,4,0,0,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(102,p 0x1b6db31281493934cf1883162882),(102,p 0x1b6d7292814939344d1483162882),(204,p 0x1b6d7292814939344b1483122082),(816,p 0x1b6d5292812939144b1483122082),(103,p 0x1b6d529281293913cb1483122082),(408,p 0x1b555252812938f34b10830e1882)] ?_
  decide +kernel

end Pure14L118
