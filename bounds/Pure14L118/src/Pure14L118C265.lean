import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28809 : Forces 14 118 11 [1,3,0,0,7,0,5,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53127 : Forces 14 118 12 [1,3,10,0,7,0,5,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step53128 : Forces 14 118 12 [1,3,10,11,7,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step92591 : Forces 14 118 13 [1,3,10,0,7,11,5,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step92592 : Forces 14 118 13 [1,3,10,12,7,11,5,0,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step92593 : Forces 14 118 13 [1,3,10,0,7,11,5,12,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174382 : Forces 14 118 16 [1,3,10,0,7,11,5,0,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174383 : Forces 14 118 16 [1,3,10,15,7,11,5,0,12,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step185093 : Forces 14 118 18 [1,3,10,0,7,11,5,15,12,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185094 : Forces 14 118 18 [1,3,10,17,7,11,5,15,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 27 ?_
  decide +kernel

theorem step185095 : Forces 14 118 18 [1,3,10,0,7,11,5,15,12,9,17,6,2] [] Required := by
  refine collision 4 7 10 12 23 ?_
  decide +kernel

theorem step181167 : Forces 14 118 17 [1,3,10,0,7,11,5,15,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step185093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174384 : Forces 14 118 16 [1,3,10,0,7,11,5,15,12,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step181167
  decide +kernel

theorem step174385 : Forces 14 118 16 [1,3,10,0,7,11,5,0,12,9,15,6,2] [] Required := by
  refine collision 4 7 10 13 23 ?_
  decide +kernel

theorem step162349 : Forces 14 118 15 [1,3,10,0,7,11,5,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step174382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174384⟩, True.intro⟩, True.intro⟩, step174385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135795 : Forces 14 118 14 [1,3,10,0,7,11,5,0,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162349
  decide +kernel

theorem step92594 : Forces 14 118 13 [1,3,10,0,7,11,5,0,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135795
  decide +kernel

theorem step92595 : Forces 14 118 13 [1,3,10,0,7,11,5,0,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step53129 : Forces 14 118 12 [1,3,10,0,7,11,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step92591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92593⟩, step92594⟩, True.intro⟩, step92595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92596 : Forces 14 118 13 [1,3,10,0,7,0,5,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step92597 : Forces 14 118 13 [1,3,10,12,7,0,5,11,0,9,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e4483143188),(1053,p 0x1b356a2a5250292722418a)] ?_
  decide +kernel

theorem step92598 : Forces 14 118 13 [1,3,10,0,7,12,5,11,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step174386 : Forces 14 118 16 [1,3,10,0,7,0,5,11,12,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174387 : Forces 14 118 16 [1,3,10,15,7,0,5,11,12,9,0,6,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step185096 : Forces 14 118 18 [1,3,10,0,7,15,5,11,12,9,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185097 : Forces 14 118 18 [1,3,10,17,7,15,5,11,12,9,0,6,2] [] Required := by
  refine collision 1 5 6 10 37 ?_
  decide +kernel

theorem step185098 : Forces 14 118 18 [1,3,10,0,7,15,5,11,12,9,17,6,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step181168 : Forces 14 118 17 [1,3,10,0,7,15,5,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step185096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174388 : Forces 14 118 16 [1,3,10,0,7,15,5,11,12,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step181168
  decide +kernel

theorem step174389 : Forces 14 118 16 [1,3,10,0,7,0,5,11,12,9,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step162350 : Forces 14 118 15 [1,3,10,0,7,0,5,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step174386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174387⟩, True.intro⟩, step174388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135796 : Forces 14 118 14 [1,3,10,0,7,0,5,11,12,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162350
  decide +kernel

theorem step92599 : Forces 14 118 13 [1,3,10,0,7,0,5,11,12,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135796
  decide +kernel

theorem step174390 : Forces 14 118 16 [1,3,10,0,7,0,5,11,0,9,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step174391 : Forces 14 118 16 [1,3,10,15,7,0,5,11,0,9,12,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step174392 : Forces 14 118 16 [1,3,10,0,7,15,5,11,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step185099 : Forces 14 118 18 [1,3,10,0,7,0,5,11,15,9,12,6,2] [17] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step185100 : Forces 14 118 18 [1,3,10,17,7,0,5,11,15,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step185101 : Forces 14 118 18 [1,3,10,0,7,17,5,11,15,9,12,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step181169 : Forces 14 118 17 [1,3,10,0,7,0,5,11,15,9,12,6,2] [] Required := by
  refine splitGap ?_ step185099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185100⟩, True.intro⟩, step185101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174393 : Forces 14 118 16 [1,3,10,0,7,0,5,11,15,9,12,6,2] [] Required := by
  refine advance 6 8 ?_ step181169
  decide +kernel

theorem step162351 : Forces 14 118 15 [1,3,10,0,7,0,5,11,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step174390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174391⟩, True.intro⟩, step174392⟩, True.intro⟩, True.intro⟩, step174393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135797 : Forces 14 118 14 [1,3,10,0,7,0,5,11,0,9,12,6,2] [] Required := by
  refine advance 0 3 ?_ step162351
  decide +kernel

theorem step92600 : Forces 14 118 13 [1,3,10,0,7,0,5,11,0,9,12,6,2] [] Required := by
  refine advance 1 3 ?_ step135797
  decide +kernel

theorem step53130 : Forces 14 118 12 [1,3,10,0,7,0,5,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step92596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92597⟩, True.intro⟩, step92598⟩, True.intro⟩, True.intro⟩, step92599⟩, True.intro⟩, step92600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92601 : Forces 14 118 13 [1,3,10,0,7,0,5,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92602 : Forces 14 118 13 [1,3,10,12,7,0,5,0,11,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174394 : Forces 14 118 16 [1,3,10,0,7,12,5,0,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174395 : Forces 14 118 16 [1,3,10,15,7,12,5,0,11,9,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step174396 : Forces 14 118 16 [1,3,10,0,7,12,5,15,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step174397 : Forces 14 118 16 [1,3,10,0,7,12,5,0,11,9,15,6,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step162352 : Forces 14 118 15 [1,3,10,0,7,12,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step174394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174396⟩, True.intro⟩, True.intro⟩, step174397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135798 : Forces 14 118 14 [1,3,10,0,7,12,5,0,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162352
  decide +kernel

theorem step92603 : Forces 14 118 13 [1,3,10,0,7,12,5,0,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135798
  decide +kernel

theorem step174398 : Forces 14 118 16 [1,3,10,0,7,0,5,12,11,9,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174399 : Forces 14 118 16 [1,3,10,15,7,0,5,12,11,9,0,6,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step174400 : Forces 14 118 16 [1,3,10,0,7,15,5,12,11,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174401 : Forces 14 118 16 [1,3,10,0,7,0,5,12,11,9,15,6,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step162353 : Forces 14 118 15 [1,3,10,0,7,0,5,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step174398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174399⟩, True.intro⟩, step174400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135799 : Forces 14 118 14 [1,3,10,0,7,0,5,12,11,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162353
  decide +kernel

theorem step92604 : Forces 14 118 13 [1,3,10,0,7,0,5,12,11,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135799
  decide +kernel

theorem step92605 : Forces 14 118 13 [1,3,10,0,7,0,5,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53131 : Forces 14 118 12 [1,3,10,0,7,0,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step92601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92602⟩, True.intro⟩, step92603⟩, True.intro⟩, step92604⟩, True.intro⟩, True.intro⟩, step92605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53132 : Forces 14 118 12 [1,3,10,0,7,0,5,0,0,9,11,6,2] [] Required := by
  refine priced 9998 [(588,p 0xdaa520e44831468a41852082902),(588,p 0xaa6420e3c731458841842082102),(1177,p 0x2a89083873182108),(588,p 0x2689083873182108)] ?_
  decide +kernel

theorem step28810 : Forces 14 118 11 [1,3,10,0,7,0,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53128⟩, True.intro⟩, step53129⟩, True.intro⟩, step53130⟩, step53131⟩, True.intro⟩, step53132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28811 : Forces 14 118 11 [1,3,0,10,7,0,5,0,0,9,0,6,2] [] Required := by
  refine priced 10002 [(429,p 0x6cd5a8daa520e4c831441882c518828c2),(500,p 0x6cd5a8daa520e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c518828c2),(71,p 0x6cd5a8baa4a0e44831439882c418820c2),(72,p 0x6cd5a8aaa4a0e44831439882c418820c2),(214,p 0xb5ac4210)] ?_
  decide +kernel

theorem step53133 : Forces 14 118 12 [1,3,0,0,7,10,5,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step53134 : Forces 14 118 12 [1,3,11,0,7,10,5,0,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step53135 : Forces 14 118 12 [1,3,0,11,7,10,5,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step92606 : Forces 14 118 13 [1,3,0,0,7,10,5,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92607 : Forces 14 118 13 [1,3,12,0,7,10,5,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92608 : Forces 14 118 13 [1,3,0,12,7,10,5,11,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step135800 : Forces 14 118 14 [1,3,0,0,7,10,5,11,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135801 : Forces 14 118 14 [1,3,13,0,7,10,5,11,12,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step135802 : Forces 14 118 14 [1,3,0,13,7,10,5,11,12,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step135803 : Forces 14 118 14 [1,3,0,0,7,10,5,11,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92609 : Forces 14 118 13 [1,3,0,0,7,10,5,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step135800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135801⟩, step135802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92610 : Forces 14 118 13 [1,3,0,0,7,10,5,11,0,9,12,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step53136 : Forces 14 118 12 [1,3,0,0,7,10,5,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step92606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92607⟩, step92608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92609⟩, True.intro⟩, step92610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92611 : Forces 14 118 13 [1,3,0,0,7,10,5,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92612 : Forces 14 118 13 [1,3,12,0,7,10,5,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92613 : Forces 14 118 13 [1,3,0,12,7,10,5,0,11,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92614 : Forces 14 118 13 [1,3,0,0,7,10,5,12,11,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step92615 : Forces 14 118 13 [1,3,0,0,7,10,5,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53137 : Forces 14 118 12 [1,3,0,0,7,10,5,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step92611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92612⟩, step92613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92614⟩, True.intro⟩, True.intro⟩, step92615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53138 : Forces 14 118 12 [1,3,0,0,7,10,5,0,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step28812 : Forces 14 118 11 [1,3,0,0,7,10,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53134⟩, step53135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53136⟩, step53137⟩, True.intro⟩, step53138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53139 : Forces 14 118 12 [1,3,0,0,7,0,5,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53140 : Forces 14 118 12 [1,3,11,0,7,0,5,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step53141 : Forces 14 118 12 [1,3,0,11,7,0,5,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step92616 : Forces 14 118 13 [1,3,0,0,7,11,5,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92617 : Forces 14 118 13 [1,3,12,0,7,11,5,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92618 : Forces 14 118 13 [1,3,0,12,7,11,5,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step135804 : Forces 14 118 14 [1,3,0,0,7,11,5,10,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step135805 : Forces 14 118 14 [1,3,13,0,7,11,5,10,12,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step135806 : Forces 14 118 14 [1,3,0,13,7,11,5,10,12,9,0,6,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step135807 : Forces 14 118 14 [1,3,0,0,7,11,5,10,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92619 : Forces 14 118 13 [1,3,0,0,7,11,5,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step135804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135805⟩, step135806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92620 : Forces 14 118 13 [1,3,0,0,7,11,5,10,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step53142 : Forces 14 118 12 [1,3,0,0,7,11,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step92616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92617⟩, step92618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92619⟩, True.intro⟩, step92620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92621 : Forces 14 118 13 [1,3,0,0,7,0,5,10,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step92622 : Forces 14 118 13 [1,3,12,0,7,0,5,10,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92623 : Forces 14 118 13 [1,3,0,12,7,0,5,10,11,9,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92624 : Forces 14 118 13 [1,3,0,0,7,12,5,10,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step92625 : Forces 14 118 13 [1,3,0,0,7,0,5,10,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53143 : Forces 14 118 12 [1,3,0,0,7,0,5,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step92621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92622⟩, step92623⟩, True.intro⟩, step92624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92626 : Forces 14 118 13 [1,3,0,0,7,0,5,10,0,9,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step92627 : Forces 14 118 13 [1,3,12,0,7,0,5,10,0,9,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92628 : Forces 14 118 13 [1,3,0,12,7,0,5,10,0,9,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92629 : Forces 14 118 13 [1,3,0,0,7,12,5,10,0,9,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step92630 : Forces 14 118 13 [1,3,0,0,7,0,5,10,12,9,11,6,2] [] Required := by
  refine priced 10003 [(526,p 0xa92628f2c518828c2),(527,p 0x990628d2c518828c2)] ?_
  decide +kernel

theorem step53144 : Forces 14 118 12 [1,3,0,0,7,0,5,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step92626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92627⟩, step92628⟩, True.intro⟩, step92629⟩, True.intro⟩, True.intro⟩, step92630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28813 : Forces 14 118 11 [1,3,0,0,7,0,5,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53140⟩, step53141⟩, True.intro⟩, step53142⟩, True.intro⟩, True.intro⟩, step53143⟩, True.intro⟩, step53144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53145 : Forces 14 118 12 [1,3,0,0,7,0,5,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92631 : Forces 14 118 13 [1,3,11,0,7,0,5,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92632 : Forces 14 118 13 [1,3,11,12,7,0,5,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92633 : Forces 14 118 13 [1,3,11,0,7,12,5,0,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step135808 : Forces 14 118 14 [1,3,11,0,7,0,5,12,10,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step135809 : Forces 14 118 14 [1,3,11,13,7,0,5,12,10,9,0,6,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step181170 : Forces 14 118 17 [1,3,11,0,7,13,5,12,10,9,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181171 : Forces 14 118 17 [1,3,11,16,7,13,5,12,10,9,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step181172 : Forces 14 118 17 [1,3,11,0,7,13,5,12,10,9,16,6,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step174402 : Forces 14 118 16 [1,3,11,0,7,13,5,12,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step181170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162354 : Forces 14 118 15 [1,3,11,0,7,13,5,12,10,9,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174402
  decide +kernel

theorem step135810 : Forces 14 118 14 [1,3,11,0,7,13,5,12,10,9,0,6,2] [] Required := by
  refine advance 1 3 ?_ step162354
  decide +kernel

theorem step135811 : Forces 14 118 14 [1,3,11,0,7,0,5,12,10,9,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step92634 : Forces 14 118 13 [1,3,11,0,7,0,5,12,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step135808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135809⟩, True.intro⟩, step135810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92635 : Forces 14 118 13 [1,3,11,0,7,0,5,0,10,9,12,6,2] [] Required := by
  refine priced 10 [(1,p 0x2a520e44831468a41852082902),(1,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step53146 : Forces 14 118 12 [1,3,11,0,7,0,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step92631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92632⟩, True.intro⟩, step92633⟩, True.intro⟩, step92634⟩, True.intro⟩, True.intro⟩, step92635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53147 : Forces 14 118 12 [1,3,0,11,7,0,5,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step92636 : Forces 14 118 13 [1,3,0,0,7,11,5,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92637 : Forces 14 118 13 [1,3,12,0,7,11,5,0,10,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step92638 : Forces 14 118 13 [1,3,0,12,7,11,5,0,10,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92639 : Forces 14 118 13 [1,3,0,0,7,11,5,12,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step92640 : Forces 14 118 13 [1,3,0,0,7,11,5,0,10,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step53148 : Forces 14 118 12 [1,3,0,0,7,11,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step92636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92637⟩, step92638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92639⟩, True.intro⟩, True.intro⟩, step92640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92641 : Forces 14 118 13 [1,3,0,0,7,0,5,11,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step92642 : Forces 14 118 13 [1,3,12,0,7,0,5,11,10,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92643 : Forces 14 118 13 [1,3,0,12,7,0,5,11,10,9,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92644 : Forces 14 118 13 [1,3,0,0,7,12,5,11,10,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step92645 : Forces 14 118 13 [1,3,0,0,7,0,5,11,10,9,12,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step53149 : Forces 14 118 12 [1,3,0,0,7,0,5,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step92641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92642⟩, step92643⟩, True.intro⟩, step92644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53150 : Forces 14 118 12 [1,3,0,0,7,0,5,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28814 : Forces 14 118 11 [1,3,0,0,7,0,5,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step53145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53146⟩, step53147⟩, True.intro⟩, step53148⟩, True.intro⟩, step53149⟩, True.intro⟩, True.intro⟩, step53150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53151 : Forces 14 118 12 [1,3,0,0,7,0,5,0,0,9,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f34518828c2),(2,p 0x1554941c88e628d24418820c2),(2,p 0x134c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53152 : Forces 14 118 12 [1,3,11,0,7,0,5,0,0,9,10,6,2] [] Required := by
  refine priced 9998 [(588,p 0xdaa520e44831468a41852082902),(588,p 0xaa6420e3c731458841842082102),(1177,p 0x2a89083873182108),(588,p 0x2689083873182108)] ?_
  decide +kernel

theorem step53153 : Forces 14 118 12 [1,3,0,11,7,0,5,0,0,9,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step53154 : Forces 14 118 12 [1,3,0,0,7,11,5,0,0,9,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step53155 : Forces 14 118 12 [1,3,0,0,7,0,5,11,0,9,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step53156 : Forces 14 118 12 [1,3,0,0,7,0,5,0,11,9,10,6,2] [] Required := by
  refine priced 10000 [(635,p 0x5ca41c990628f2c518828c2),(159,p 0x54941c88e628f2c518828c2),(158,p 0x54941c78e628b24418820c2),(635,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step28815 : Forces 14 118 11 [1,3,0,0,7,0,5,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step53151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53152⟩, step53153⟩, True.intro⟩, step53154⟩, True.intro⟩, step53155⟩, step53156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15368 : Forces 14 118 10 [1,3,0,0,7,0,5,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28810⟩, step28811⟩, True.intro⟩, step28812⟩, True.intro⟩, step28813⟩, step28814⟩, True.intro⟩, step28815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28816 : Forces 14 118 11 [1,3,0,0,7,0,5,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28817 : Forces 14 118 11 [1,3,10,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step28818 : Forces 14 118 11 [1,3,0,10,7,0,5,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step28819 : Forces 14 118 11 [1,3,0,0,7,10,5,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step28820 : Forces 14 118 11 [1,3,0,0,7,0,5,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step53157 : Forces 14 118 12 [1,3,0,0,7,0,5,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53158 : Forces 14 118 12 [1,3,11,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step92646 : Forces 14 118 13 [1,3,0,11,7,0,5,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92647 : Forces 14 118 13 [1,3,12,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92648 : Forces 14 118 13 [1,3,0,11,7,12,5,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92649 : Forces 14 118 13 [1,3,0,11,7,0,5,12,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92650 : Forces 14 118 13 [1,3,0,11,7,0,5,0,10,12,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step53159 : Forces 14 118 12 [1,3,0,11,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step92646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92647⟩, True.intro⟩, True.intro⟩, step92648⟩, True.intro⟩, step92649⟩, True.intro⟩, step92650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92651 : Forces 14 118 13 [1,3,0,0,7,11,5,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92652 : Forces 14 118 13 [1,3,12,0,7,11,5,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135812 : Forces 14 118 14 [1,3,0,12,7,11,5,0,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135813 : Forces 14 118 14 [1,3,13,12,7,11,5,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135814 : Forces 14 118 14 [1,3,0,12,7,11,5,13,10,0,9,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step135815 : Forces 14 118 14 [1,3,0,12,7,11,5,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step92653 : Forces 14 118 13 [1,3,0,12,7,11,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step135812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135814⟩, True.intro⟩, step135815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92654 : Forces 14 118 13 [1,3,0,0,7,11,5,12,10,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92655 : Forces 14 118 13 [1,3,0,0,7,11,5,0,10,12,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2a520e250610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step53160 : Forces 14 118 12 [1,3,0,0,7,11,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step92651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92652⟩, step92653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92654⟩, True.intro⟩, step92655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92656 : Forces 14 118 13 [1,3,0,0,7,0,5,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step92657 : Forces 14 118 13 [1,3,12,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135816 : Forces 14 118 14 [1,3,0,12,7,0,5,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135817 : Forces 14 118 14 [1,3,13,12,7,0,5,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162355 : Forces 14 118 15 [1,3,0,12,7,13,5,11,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step162356 : Forces 14 118 15 [1,3,14,12,7,13,5,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162357 : Forces 14 118 15 [1,3,0,12,7,13,5,11,10,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step135818 : Forces 14 118 14 [1,3,0,12,7,13,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step162355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135819 : Forces 14 118 14 [1,3,0,12,7,0,5,11,10,13,9,6,2] [] Required := by
  refine priced 9999 [(370,p 0x4c831441882c518828c2),(371,p 0x4c831439882c518828c2),(370,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step92658 : Forces 14 118 13 [1,3,0,12,7,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step135816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135817⟩, True.intro⟩, True.intro⟩, step135818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92659 : Forces 14 118 13 [1,3,0,0,7,12,5,11,10,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92660 : Forces 14 118 13 [1,3,0,0,7,0,5,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step53161 : Forces 14 118 12 [1,3,0,0,7,0,5,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step92656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92657⟩, step92658⟩, True.intro⟩, step92659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53162 : Forces 14 118 12 [1,3,0,0,7,0,5,0,10,11,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step28821 : Forces 14 118 11 [1,3,0,0,7,0,5,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step53157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53158⟩, step53159⟩, True.intro⟩, step53160⟩, True.intro⟩, step53161⟩, True.intro⟩, step53162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53163 : Forces 14 118 12 [1,3,0,0,7,0,5,0,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f34518828c2),(2,p 0x1554941c88e628d24418820c2),(2,p 0x134c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53164 : Forces 14 118 12 [1,3,11,0,7,0,5,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step92661 : Forces 14 118 13 [1,3,0,11,7,0,5,0,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92662 : Forces 14 118 13 [1,3,12,11,7,0,5,0,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92663 : Forces 14 118 13 [1,3,0,11,7,12,5,0,0,10,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92664 : Forces 14 118 13 [1,3,0,11,7,0,5,12,0,10,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92665 : Forces 14 118 13 [1,3,0,11,7,0,5,0,12,10,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step53165 : Forces 14 118 12 [1,3,0,11,7,0,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step92661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92662⟩, True.intro⟩, True.intro⟩, step92663⟩, True.intro⟩, step92664⟩, step92665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53166 : Forces 14 118 12 [1,3,0,0,7,11,5,0,0,10,9,6,2] [] Required := by
  refine priced 10002 [(667,p 0xdaa520e250610828f2c518828c2),(666,p 0x553210710830d1c318818c2),(667,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step92666 : Forces 14 118 13 [1,3,0,0,7,0,5,11,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step92667 : Forces 14 118 13 [1,3,12,0,7,0,5,11,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92668 : Forces 14 118 13 [1,3,0,12,7,0,5,11,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step92669 : Forces 14 118 13 [1,3,0,0,7,12,5,11,0,10,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92670 : Forces 14 118 13 [1,3,0,0,7,0,5,11,12,10,9,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step53167 : Forces 14 118 12 [1,3,0,0,7,0,5,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step92666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92667⟩, step92668⟩, True.intro⟩, step92669⟩, True.intro⟩, True.intro⟩, step92670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53168 : Forces 14 118 12 [1,3,0,0,7,0,5,0,11,10,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step28822 : Forces 14 118 11 [1,3,0,0,7,0,5,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step53163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53164⟩, step53165⟩, True.intro⟩, step53166⟩, True.intro⟩, step53167⟩, step53168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15369 : Forces 14 118 10 [1,3,0,0,7,0,5,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28817⟩, step28818⟩, True.intro⟩, step28819⟩, True.intro⟩, step28820⟩, step28821⟩, step28822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15370 : Forces 14 118 10 [1,3,0,0,0,7,5,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step15371 : Forces 14 118 10 [1,3,9,0,0,7,5,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

end Pure14L118
