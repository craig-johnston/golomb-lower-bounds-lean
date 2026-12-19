import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35037 : Forces 14 118 11 [1,4,0,0,7,0,3,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66695 : Forces 14 118 12 [1,4,10,0,7,0,3,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step66696 : Forces 14 118 12 [1,4,10,11,7,0,3,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x6cd5a8dae520e4c83143988),(422,p 0x6cd5a8caa520e4c83143988),(94,p 0x6cd5a8ba64a0e4473143188),(235,p 0x3662d4553250722398a),(141,p 0x365ad4553210722398a),(47,p 0x6ad64d321071e318a),(93,p 0x6ad64c8420398c),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step66697 : Forces 14 118 12 [1,4,10,0,7,11,3,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step66698 : Forces 14 118 12 [1,4,10,0,7,0,3,11,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step113252 : Forces 14 118 13 [1,4,10,0,7,0,3,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113253 : Forces 14 118 13 [1,4,10,12,7,0,3,0,11,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step113254 : Forces 14 118 13 [1,4,10,0,7,12,3,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113255 : Forces 14 118 13 [1,4,10,0,7,0,3,12,11,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113256 : Forces 14 118 13 [1,4,10,0,7,0,3,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step66699 : Forces 14 118 12 [1,4,10,0,7,0,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step113252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113253⟩, True.intro⟩, step113254⟩, True.intro⟩, step113255⟩, True.intro⟩, True.intro⟩, step113256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66700 : Forces 14 118 12 [1,4,10,0,7,0,3,0,0,9,11,6,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35038 : Forces 14 118 11 [1,4,10,0,7,0,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step66695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66696⟩, True.intro⟩, step66697⟩, True.intro⟩, step66698⟩, step66699⟩, True.intro⟩, step66700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35039 : Forces 14 118 11 [1,4,0,10,7,0,3,0,0,9,0,6,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a8dae520e4c8314418834518828c2),(175,p 0x6cd5a8dae520e4c8314398834518828c2),(176,p 0x6cd5a8daa520e4c831439882c518828c2),(351,p 0x6cd5a8baa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step66701 : Forces 14 118 12 [1,4,0,0,7,10,3,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step66702 : Forces 14 118 12 [1,4,11,0,7,10,3,0,0,9,0,6,2] [] Required := by
  refine priced 9999 [(357,p 0x366ad46d7290714830941488e41872083902),(1250,p 0xd96b51544841c2908),(1429,p 0x16b59544841c2108)] ?_
  decide +kernel

theorem step66703 : Forces 14 118 12 [1,4,0,11,7,10,3,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x1b356a36a948389418420a2c518828c2),(357,p 0xd98b5154c941c420c24418820c2),(358,p 0xd98b5154c941c420c24318818c2)] ?_
  decide +kernel

theorem step66704 : Forces 14 118 12 [1,4,0,0,7,10,3,11,0,9,0,6,2] [] Required := by
  refine priced 10002 [(676,p 0x1b356a2e5250292712930f2c418820c2),(675,p 0xd9ab515292812938d24418820c2),(271,p 0xd96b515252812938b1c318818c2),(135,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step66705 : Forces 14 118 12 [1,4,0,0,7,10,3,0,11,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step66706 : Forces 14 118 12 [1,4,0,0,7,10,3,0,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step35040 : Forces 14 118 11 [1,4,0,0,7,10,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step66701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66702⟩, step66703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66704⟩, step66705⟩, True.intro⟩, step66706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66707 : Forces 14 118 12 [1,4,0,0,7,0,3,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113257 : Forces 14 118 13 [1,4,11,0,7,0,3,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step113258 : Forces 14 118 13 [1,4,11,12,7,0,3,10,0,9,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step113259 : Forces 14 118 13 [1,4,11,0,7,12,3,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step168190 : Forces 14 118 15 [1,4,11,0,7,0,3,10,12,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step168191 : Forces 14 118 15 [1,4,11,14,7,0,3,10,12,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step168192 : Forces 14 118 15 [1,4,11,0,7,14,3,10,12,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step168193 : Forces 14 118 15 [1,4,11,0,7,0,3,10,12,9,14,6,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step150487 : Forces 14 118 14 [1,4,11,0,7,0,3,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step168190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168191⟩, True.intro⟩, step168192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113260 : Forces 14 118 13 [1,4,11,0,7,0,3,10,12,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step150487
  decide +kernel

theorem step113261 : Forces 14 118 13 [1,4,11,0,7,0,3,10,0,9,12,6,2] [] Required := by
  refine priced 10002 [(556,p 0x5ca4a0524e44831468a41852082902),(555,p 0x5ca4a0524e44831458a41842082102),(556,p 0x1525281293911cc5162106)] ?_
  decide +kernel

theorem step66708 : Forces 14 118 12 [1,4,11,0,7,0,3,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step113257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113258⟩, True.intro⟩, step113259⟩, True.intro⟩, True.intro⟩, step113260⟩, True.intro⟩, step113261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66709 : Forces 14 118 12 [1,4,0,11,7,0,3,10,0,9,0,6,2] [] Required := by
  refine priced 10001 [(654,p 0x366ad46cb4a0524e4c831441882c518828c2),(65,p 0x366ad45ca4a0524e44831439882c518828c2),(327,p 0x366ad454a4a0524e44831439882c518828c2),(65,p 0x1b356a2a5250292722398a2c518828c2)] ?_
  decide +kernel

theorem step66710 : Forces 14 118 12 [1,4,0,0,7,11,3,10,0,9,0,6,2] [] Required := by
  refine priced 10002 [(676,p 0x1b356a2e5250292712930f2c418820c2),(675,p 0xd9ab515292812938d24418820c2),(271,p 0xd96b515252812938b1c318818c2),(135,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step66711 : Forces 14 118 12 [1,4,0,0,7,0,3,10,11,9,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step113262 : Forces 14 118 13 [1,4,0,0,7,0,3,10,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113263 : Forces 14 118 13 [1,4,12,0,7,0,3,10,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113264 : Forces 14 118 13 [1,4,0,12,7,0,3,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step113265 : Forces 14 118 13 [1,4,0,0,7,12,3,10,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step113266 : Forces 14 118 13 [1,4,0,0,7,0,3,10,12,9,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step66712 : Forces 14 118 12 [1,4,0,0,7,0,3,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step113262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113263⟩, step113264⟩, True.intro⟩, step113265⟩, True.intro⟩, True.intro⟩, step113266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35041 : Forces 14 118 11 [1,4,0,0,7,0,3,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step66707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66708⟩, step66709⟩, True.intro⟩, step66710⟩, True.intro⟩, True.intro⟩, step66711⟩, True.intro⟩, step66712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66713 : Forces 14 118 12 [1,4,0,0,7,0,3,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step113267 : Forces 14 118 13 [1,4,11,0,7,0,3,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113268 : Forces 14 118 13 [1,4,11,12,7,0,3,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step113269 : Forces 14 118 13 [1,4,11,0,7,12,3,0,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step113270 : Forces 14 118 13 [1,4,11,0,7,0,3,12,10,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113271 : Forces 14 118 13 [1,4,11,0,7,0,3,0,10,9,12,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a520e4c831478a41852082902),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step66714 : Forces 14 118 12 [1,4,11,0,7,0,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step113267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113268⟩, True.intro⟩, step113269⟩, True.intro⟩, step113270⟩, True.intro⟩, True.intro⟩, step113271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66715 : Forces 14 118 12 [1,4,0,11,7,0,3,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step66716 : Forces 14 118 12 [1,4,0,0,7,11,3,0,10,9,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e250610828f2c518828c2),(477,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step66717 : Forces 14 118 12 [1,4,0,0,7,0,3,11,10,9,0,6,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step66718 : Forces 14 118 12 [1,4,0,0,7,0,3,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step35042 : Forces 14 118 11 [1,4,0,0,7,0,3,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step66713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66714⟩, step66715⟩, True.intro⟩, step66716⟩, True.intro⟩, step66717⟩, True.intro⟩, True.intro⟩, step66718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35043 : Forces 14 118 11 [1,4,0,0,7,0,3,0,0,9,10,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18596 : Forces 14 118 10 [1,4,0,0,7,0,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step35037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35038⟩, step35039⟩, True.intro⟩, step35040⟩, True.intro⟩, step35041⟩, step35042⟩, True.intro⟩, step35043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35044 : Forces 14 118 11 [1,4,0,0,7,0,3,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step35045 : Forces 14 118 11 [1,4,10,0,7,0,3,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step35046 : Forces 14 118 11 [1,4,0,10,7,0,3,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step35047 : Forces 14 118 11 [1,4,0,0,7,10,3,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step66719 : Forces 14 118 12 [1,4,0,0,7,0,3,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step66720 : Forces 14 118 12 [1,4,11,0,7,0,3,10,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113272 : Forces 14 118 13 [1,4,0,11,7,0,3,10,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step113273 : Forces 14 118 13 [1,4,12,11,7,0,3,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113274 : Forces 14 118 13 [1,4,0,11,7,12,3,10,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step168194 : Forces 14 118 15 [1,4,0,11,7,0,3,10,12,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168195 : Forces 14 118 15 [1,4,14,11,7,0,3,10,12,0,9,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step168196 : Forces 14 118 15 [1,4,0,11,7,14,3,10,12,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step168197 : Forces 14 118 15 [1,4,0,11,7,0,3,10,12,14,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150488 : Forces 14 118 14 [1,4,0,11,7,0,3,10,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step168194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168195⟩, True.intro⟩, True.intro⟩, step168196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113275 : Forces 14 118 13 [1,4,0,11,7,0,3,10,12,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150488
  decide +kernel

theorem step113276 : Forces 14 118 13 [1,4,0,11,7,0,3,10,0,12,9,6,2] [] Required := by
  refine priced 10000 [(556,p 0x6cb4a0524e4c831441882c518828c2),(277,p 0x64a4a0524e44831439882c518828c2),(278,p 0x5ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step66721 : Forces 14 118 12 [1,4,0,11,7,0,3,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step113272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113273⟩, True.intro⟩, True.intro⟩, step113274⟩, True.intro⟩, True.intro⟩, step113275⟩, step113276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66722 : Forces 14 118 12 [1,4,0,0,7,11,3,10,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x6d5292812938d24418820c2),(1,p 0x2a99294091c318818c2),(2,p 0x5494a42108)] ?_
  decide +kernel

theorem step113277 : Forces 14 118 13 [1,4,0,0,7,0,3,10,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step113278 : Forces 14 118 13 [1,4,12,0,7,0,3,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168198 : Forces 14 118 15 [1,4,0,12,7,0,3,10,11,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168199 : Forces 14 118 15 [1,4,14,12,7,0,3,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step168200 : Forces 14 118 15 [1,4,0,12,7,14,3,10,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step168201 : Forces 14 118 15 [1,4,0,12,7,0,3,10,11,14,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150489 : Forces 14 118 14 [1,4,0,12,7,0,3,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step168198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168199⟩, True.intro⟩, True.intro⟩, step168200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113279 : Forces 14 118 13 [1,4,0,12,7,0,3,10,11,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150489
  decide +kernel

theorem step113280 : Forces 14 118 13 [1,4,0,0,7,12,3,10,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113281 : Forces 14 118 13 [1,4,0,0,7,0,3,10,11,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step66723 : Forces 14 118 12 [1,4,0,0,7,0,3,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step113277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113278⟩, step113279⟩, True.intro⟩, step113280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113282 : Forces 14 118 13 [1,4,0,0,7,0,3,10,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113283 : Forces 14 118 13 [1,4,12,0,7,0,3,10,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168202 : Forces 14 118 15 [1,4,0,12,7,0,3,10,0,11,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168203 : Forces 14 118 15 [1,4,14,12,7,0,3,10,0,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step168204 : Forces 14 118 15 [1,4,0,12,7,14,3,10,0,11,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step168205 : Forces 14 118 15 [1,4,0,12,7,0,3,10,14,11,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step150490 : Forces 14 118 14 [1,4,0,12,7,0,3,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step168202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168203⟩, True.intro⟩, True.intro⟩, step168204⟩, True.intro⟩, True.intro⟩, step168205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113284 : Forces 14 118 13 [1,4,0,12,7,0,3,10,0,11,9,6,2] [] Required := by
  refine advance 6 8 ?_ step150490
  decide +kernel

theorem step113285 : Forces 14 118 13 [1,4,0,0,7,12,3,10,0,11,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113286 : Forces 14 118 13 [1,4,0,0,7,0,3,10,12,11,9,6,2] [] Required := by
  refine priced 21 [(1,p 0xa92628f34518828c2),(1,p 0x990628f2c518828c2)] ?_
  decide +kernel

theorem step66724 : Forces 14 118 12 [1,4,0,0,7,0,3,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step113282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113283⟩, step113284⟩, True.intro⟩, step113285⟩, True.intro⟩, True.intro⟩, step113286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35048 : Forces 14 118 11 [1,4,0,0,7,0,3,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step66719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66720⟩, step66721⟩, True.intro⟩, step66722⟩, True.intro⟩, True.intro⟩, step66723⟩, step66724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66725 : Forces 14 118 12 [1,4,0,0,7,0,3,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66726 : Forces 14 118 12 [1,4,11,0,7,0,3,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113287 : Forces 14 118 13 [1,4,0,11,7,0,3,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113288 : Forces 14 118 13 [1,4,12,11,7,0,3,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113289 : Forces 14 118 13 [1,4,0,11,7,12,3,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113290 : Forces 14 118 13 [1,4,0,11,7,0,3,12,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113291 : Forces 14 118 13 [1,4,0,11,7,0,3,0,10,12,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step66727 : Forces 14 118 12 [1,4,0,11,7,0,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step113287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113288⟩, True.intro⟩, True.intro⟩, step113289⟩, True.intro⟩, step113290⟩, True.intro⟩, step113291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66728 : Forces 14 118 12 [1,4,0,0,7,11,3,0,10,0,9,6,2] [] Required := by
  refine priced 9999 [(417,p 0x1b35492a520e250612828f2c518828c2),(416,p 0x1b35492a520e250610828f2c518828c2),(417,p 0x5ca524990838b1c318818c2),(417,p 0xa528890838b1c318818c2)] ?_
  decide +kernel

theorem step113292 : Forces 14 118 13 [1,4,0,0,7,0,3,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step113293 : Forces 14 118 13 [1,4,12,0,7,0,3,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150491 : Forces 14 118 14 [1,4,0,12,7,0,3,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150492 : Forces 14 118 14 [1,4,13,12,7,0,3,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150493 : Forces 14 118 14 [1,4,0,12,7,13,3,11,10,0,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step150494 : Forces 14 118 14 [1,4,0,12,7,0,3,11,10,13,9,6,2] [] Required := by
  refine priced 10000 [(798,p 0x4c831439882c518828c2),(94,p 0x447314318824418820c2),(235,p 0x22398a24418820c2),(141,p 0x22398a1c318818c2),(47,p 0x1e318a1c318818c2),(93,p 0x398c1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step113294 : Forces 14 118 13 [1,4,0,12,7,0,3,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step150491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150492⟩, True.intro⟩, True.intro⟩, step150493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113295 : Forces 14 118 13 [1,4,0,0,7,12,3,11,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113296 : Forces 14 118 13 [1,4,0,0,7,0,3,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step66729 : Forces 14 118 12 [1,4,0,0,7,0,3,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step113292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113293⟩, step113294⟩, True.intro⟩, step113295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66730 : Forces 14 118 12 [1,4,0,0,7,0,3,0,10,11,9,6,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c990628f2c518828c2),(357,p 0x4c941c88e628b24418820c2),(358,p 0x4c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step35049 : Forces 14 118 11 [1,4,0,0,7,0,3,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step66725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66726⟩, step66727⟩, True.intro⟩, step66728⟩, True.intro⟩, step66729⟩, True.intro⟩, step66730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35050 : Forces 14 118 11 [1,4,0,0,7,0,3,0,0,10,9,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18597 : Forces 14 118 10 [1,4,0,0,7,0,3,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step35044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35045⟩, step35046⟩, True.intro⟩, step35047⟩, True.intro⟩, step35048⟩, step35049⟩, step35050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
