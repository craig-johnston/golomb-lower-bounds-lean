import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18669 : Forces 14 118 10 [1,7,5,0,0,0,3,0,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a278c41852082902),(2,p 0x1b6d554941c89e68841842082102),(2,p 0x1b5534c841c79a2108)] ?_
  decide +kernel

theorem step18670 : Forces 14 118 10 [1,7,5,9,0,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4d11ca40a51852882942),(715,p 0x1b6554c941c89e2948)] ?_
  decide +kernel

theorem step35204 : Forces 14 118 11 [1,7,5,0,9,0,3,0,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step35205 : Forces 14 118 11 [1,7,5,10,9,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step35206 : Forces 14 118 11 [1,7,5,0,9,10,3,0,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step35207 : Forces 14 118 11 [1,7,5,0,9,0,3,10,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step66981 : Forces 14 118 12 [1,7,5,0,9,0,3,0,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step66982 : Forces 14 118 12 [1,7,5,11,9,0,3,0,10,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step66983 : Forces 14 118 12 [1,7,5,0,9,11,3,0,10,0,0,4,2] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa495290712830941478c41852082902),(953,p 0x1b5ca524992838841858841842082102),(476,p 0x5ca5284210),(1428,p 0x2e5294),(477,p 0x5294)] ?_
  decide +kernel

theorem step66984 : Forces 14 118 12 [1,7,5,0,9,0,3,11,10,0,0,4,2] [] Required := by
  refine priced 9999 [(588,p 0x36d96a48a520528e4c831468a41852082902),(588,p 0x1b6ca524529044731458a41842082102),(589,p 0x36a94a48f18c5122106),(588,p 0x5ca528318c)] ?_
  decide +kernel

theorem step168357 : Forces 14 118 15 [1,7,5,0,9,0,3,0,10,11,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step168358 : Forces 14 118 15 [1,7,5,14,9,0,3,0,10,11,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step177709 : Forces 14 118 16 [1,7,5,0,9,14,3,0,10,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177710 : Forces 14 118 16 [1,7,5,15,9,14,3,0,10,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step183343 : Forces 14 118 17 [1,7,5,0,9,14,3,15,10,11,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183344 : Forces 14 118 17 [1,7,5,16,9,14,3,15,10,11,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step183345 : Forces 14 118 17 [1,7,5,0,9,14,3,15,10,11,16,4,2] [] Required := by
  refine collision 4 8 8 12 41 ?_
  decide +kernel

theorem step177711 : Forces 14 118 16 [1,7,5,0,9,14,3,15,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step183343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177712 : Forces 14 118 16 [1,7,5,0,9,14,3,0,10,11,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168359 : Forces 14 118 15 [1,7,5,0,9,14,3,0,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step177709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177711⟩, True.intro⟩, True.intro⟩, step177712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177713 : Forces 14 118 16 [1,7,5,0,9,0,3,14,10,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177714 : Forces 14 118 16 [1,7,5,15,9,0,3,14,10,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step177715 : Forces 14 118 16 [1,7,5,0,9,15,3,14,10,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step177716 : Forces 14 118 16 [1,7,5,0,9,0,3,14,10,11,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168360 : Forces 14 118 15 [1,7,5,0,9,0,3,14,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step177713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177714⟩, True.intro⟩, step177715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168361 : Forces 14 118 15 [1,7,5,0,9,0,3,0,10,11,14,4,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step150693 : Forces 14 118 14 [1,7,5,0,9,0,3,0,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step168357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168358⟩, True.intro⟩, step168359⟩, True.intro⟩, step168360⟩, True.intro⟩, True.intro⟩, step168361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113628 : Forces 14 118 13 [1,7,5,0,9,0,3,0,10,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150693
  decide +kernel

theorem step66985 : Forces 14 118 12 [1,7,5,0,9,0,3,0,10,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step113628
  decide +kernel

theorem step66986 : Forces 14 118 12 [1,7,5,0,9,0,3,0,10,0,11,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e44731458a41842082102),(1428,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step35208 : Forces 14 118 11 [1,7,5,0,9,0,3,0,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step66981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66982⟩, True.intro⟩, step66983⟩, True.intro⟩, step66984⟩, True.intro⟩, step66985⟩, step66986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66987 : Forces 14 118 12 [1,7,5,0,9,0,3,0,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step66988 : Forces 14 118 12 [1,7,5,11,9,0,3,0,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step66989 : Forces 14 118 12 [1,7,5,0,9,11,3,0,0,10,0,4,2] [] Required := by
  refine priced 4999 [(294,p 0x366ad46d5290712830841478e41872083902),(294,p 0x16b59344841c2108),(1765,p 0x2d6b264210),(294,p 0x5ad6)] ?_
  decide +kernel

theorem step66990 : Forces 14 118 12 [1,7,5,0,9,0,3,11,0,10,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44831458a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step168362 : Forces 14 118 15 [1,7,5,0,9,0,3,0,11,10,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step168363 : Forces 14 118 15 [1,7,5,14,9,0,3,0,11,10,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step177717 : Forces 14 118 16 [1,7,5,0,9,14,3,0,11,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177718 : Forces 14 118 16 [1,7,5,15,9,14,3,0,11,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step177719 : Forces 14 118 16 [1,7,5,0,9,14,3,15,11,10,0,4,2] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step177720 : Forces 14 118 16 [1,7,5,0,9,14,3,0,11,10,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168364 : Forces 14 118 15 [1,7,5,0,9,14,3,0,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step177717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177719⟩, True.intro⟩, True.intro⟩, step177720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177721 : Forces 14 118 16 [1,7,5,0,9,0,3,14,11,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177722 : Forces 14 118 16 [1,7,5,15,9,0,3,14,11,10,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step183346 : Forces 14 118 17 [1,7,5,0,9,15,3,14,11,10,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183347 : Forces 14 118 17 [1,7,5,16,9,15,3,14,11,10,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step183348 : Forces 14 118 17 [1,7,5,0,9,15,3,14,11,10,16,4,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step177723 : Forces 14 118 16 [1,7,5,0,9,15,3,14,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step183346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177724 : Forces 14 118 16 [1,7,5,0,9,0,3,14,11,10,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step168365 : Forces 14 118 15 [1,7,5,0,9,0,3,14,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step177721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177722⟩, True.intro⟩, step177723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168366 : Forces 14 118 15 [1,7,5,0,9,0,3,0,11,10,14,4,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step150694 : Forces 14 118 14 [1,7,5,0,9,0,3,0,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step168362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168363⟩, True.intro⟩, step168364⟩, True.intro⟩, step168365⟩, True.intro⟩, True.intro⟩, step168366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113629 : Forces 14 118 13 [1,7,5,0,9,0,3,0,11,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150694
  decide +kernel

theorem step66991 : Forces 14 118 12 [1,7,5,0,9,0,3,0,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step113629
  decide +kernel

theorem step66992 : Forces 14 118 12 [1,7,5,0,9,0,3,0,0,10,11,4,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35209 : Forces 14 118 11 [1,7,5,0,9,0,3,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step66987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66988⟩, True.intro⟩, step66989⟩, True.intro⟩, step66990⟩, step66991⟩, True.intro⟩, step66992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35210 : Forces 14 118 11 [1,7,5,0,9,0,3,0,0,0,10,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x36ba64a0e44731458a41842082102),(1428,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step18671 : Forces 14 118 10 [1,7,5,0,9,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35205⟩, True.intro⟩, step35206⟩, True.intro⟩, step35207⟩, step35208⟩, step35209⟩, step35210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18672 : Forces 14 118 10 [1,7,5,0,0,9,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step18673 : Forces 14 118 10 [1,7,5,0,0,0,3,9,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step35211 : Forces 14 118 11 [1,7,5,0,0,0,3,0,9,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step35212 : Forces 14 118 11 [1,7,5,10,0,0,3,0,9,0,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step66993 : Forces 14 118 12 [1,7,5,0,10,0,3,0,9,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step66994 : Forces 14 118 12 [1,7,5,11,10,0,3,0,9,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step66995 : Forces 14 118 12 [1,7,5,0,10,11,3,0,9,0,0,4,2] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa495290712830941478c41852082902),(953,p 0x1b5ca524992838841858841842082102),(476,p 0x5ca5284210),(1428,p 0x2e5294),(477,p 0x5294)] ?_
  decide +kernel

theorem step66996 : Forces 14 118 12 [1,7,5,0,10,0,3,11,9,0,0,4,2] [] Required := by
  refine priced 9999 [(588,p 0x36d96a48a520528e4c831468a41852082902),(588,p 0x1b6ca524529044731458a41842082102),(589,p 0x36a94a48f18c5122106),(588,p 0x5ca528318c)] ?_
  decide +kernel

theorem step168367 : Forces 14 118 15 [1,7,5,0,10,0,3,0,9,11,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step168368 : Forces 14 118 15 [1,7,5,14,10,0,3,0,9,11,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step177725 : Forces 14 118 16 [1,7,5,0,10,14,3,0,9,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177726 : Forces 14 118 16 [1,7,5,15,10,14,3,0,9,11,0,4,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step177727 : Forces 14 118 16 [1,7,5,0,10,14,3,15,9,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step183349 : Forces 14 118 17 [1,7,5,0,10,14,3,0,9,11,15,4,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step183350 : Forces 14 118 17 [1,7,5,16,10,14,3,0,9,11,15,4,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step183351 : Forces 14 118 17 [1,7,5,0,10,14,3,16,9,11,15,4,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step177728 : Forces 14 118 16 [1,7,5,0,10,14,3,0,9,11,15,4,2] [] Required := by
  refine splitGap ?_ step183349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168369 : Forces 14 118 15 [1,7,5,0,10,14,3,0,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step177725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177727⟩, True.intro⟩, True.intro⟩, step177728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177729 : Forces 14 118 16 [1,7,5,0,10,0,3,14,9,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177730 : Forces 14 118 16 [1,7,5,15,10,0,3,14,9,11,0,4,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step183352 : Forces 14 118 17 [1,7,5,0,10,15,3,14,9,11,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183353 : Forces 14 118 17 [1,7,5,16,10,15,3,14,9,11,0,4,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step183354 : Forces 14 118 17 [1,7,5,0,10,15,3,14,9,11,16,4,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step177731 : Forces 14 118 16 [1,7,5,0,10,15,3,14,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step183352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177732 : Forces 14 118 16 [1,7,5,0,10,0,3,14,9,11,15,4,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step168370 : Forces 14 118 15 [1,7,5,0,10,0,3,14,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step177729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177730⟩, True.intro⟩, step177731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168371 : Forces 14 118 15 [1,7,5,0,10,0,3,0,9,11,14,4,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step150695 : Forces 14 118 14 [1,7,5,0,10,0,3,0,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step168367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168368⟩, True.intro⟩, step168369⟩, True.intro⟩, step168370⟩, True.intro⟩, True.intro⟩, step168371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113630 : Forces 14 118 13 [1,7,5,0,10,0,3,0,9,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150695
  decide +kernel

theorem step66997 : Forces 14 118 12 [1,7,5,0,10,0,3,0,9,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step113630
  decide +kernel

theorem step66998 : Forces 14 118 12 [1,7,5,0,10,0,3,0,9,0,11,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e44731458a41842082102),(1428,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step35213 : Forces 14 118 11 [1,7,5,0,10,0,3,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step66993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66994⟩, True.intro⟩, step66995⟩, True.intro⟩, step66996⟩, True.intro⟩, step66997⟩, step66998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35214 : Forces 14 118 11 [1,7,5,0,0,10,3,0,9,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step35215 : Forces 14 118 11 [1,7,5,0,0,0,3,10,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step66999 : Forces 14 118 12 [1,7,5,0,0,0,3,0,9,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step67000 : Forces 14 118 12 [1,7,5,11,0,0,3,0,9,10,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4d11ca40a51852882942),(715,p 0x3662d44c941c89e2948)] ?_
  decide +kernel

theorem step168372 : Forces 14 118 15 [1,7,5,0,11,0,3,0,9,10,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step168373 : Forces 14 118 15 [1,7,5,14,11,0,3,0,9,10,0,4,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step177733 : Forces 14 118 16 [1,7,5,0,11,14,3,0,9,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177734 : Forces 14 118 16 [1,7,5,15,11,14,3,0,9,10,0,4,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step183355 : Forces 14 118 17 [1,7,5,0,11,14,3,15,9,10,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183356 : Forces 14 118 17 [1,7,5,16,11,14,3,15,9,10,0,4,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step183357 : Forces 14 118 17 [1,7,5,0,11,14,3,15,9,10,16,4,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step177735 : Forces 14 118 16 [1,7,5,0,11,14,3,15,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step183355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177736 : Forces 14 118 16 [1,7,5,0,11,14,3,0,9,10,15,4,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step168374 : Forces 14 118 15 [1,7,5,0,11,14,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step177733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177735⟩, True.intro⟩, True.intro⟩, step177736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168375 : Forces 14 118 15 [1,7,5,0,11,0,3,14,9,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444731458a41842082102)] ?_
  decide +kernel

theorem step168376 : Forces 14 118 15 [1,7,5,0,11,0,3,0,9,10,14,4,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step150696 : Forces 14 118 14 [1,7,5,0,11,0,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step168372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168373⟩, True.intro⟩, step168374⟩, True.intro⟩, step168375⟩, True.intro⟩, True.intro⟩, step168376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113631 : Forces 14 118 13 [1,7,5,0,11,0,3,0,9,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150696
  decide +kernel

theorem step67001 : Forces 14 118 12 [1,7,5,0,11,0,3,0,9,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step113631
  decide +kernel

theorem step67002 : Forces 14 118 12 [1,7,5,0,0,11,3,0,9,10,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step67003 : Forces 14 118 12 [1,7,5,0,0,0,3,11,9,10,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a899e58a41842082102)] ?_
  decide +kernel

theorem step67004 : Forces 14 118 12 [1,7,5,0,0,0,3,0,9,10,11,4,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a278a41852082902),(422,p 0x54a41c9a278a41852082902),(94,p 0x4c941c89e68841842082102),(235,p 0x4c941c89e58841842082102),(141,p 0x4c841c89e2108),(47,p 0x4c841c79a2108),(93,p 0x84207962108),(47,p 0x318c)] ?_
  decide +kernel

theorem step35216 : Forces 14 118 11 [1,7,5,0,0,0,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step66999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67000⟩, step67001⟩, step67002⟩, True.intro⟩, step67003⟩, True.intro⟩, True.intro⟩, step67004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35217 : Forces 14 118 11 [1,7,5,0,0,0,3,0,9,0,10,4,2] [] Required := by
  refine priced 11 [(1,p 0x365a924c941c89e58841842082102),(1,p 0x2e52924c941c79e58841842082102),(1,p 0x2a529244841c7962108)] ?_
  decide +kernel

theorem step18674 : Forces 14 118 10 [1,7,5,0,0,0,3,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step35211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35212⟩, step35213⟩, step35214⟩, True.intro⟩, step35215⟩, True.intro⟩, step35216⟩, step35217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35218 : Forces 14 118 11 [1,7,5,0,0,0,3,0,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step35219 : Forces 14 118 11 [1,7,5,10,0,0,3,0,0,9,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4d11ca40a51852882942),(715,p 0xd98b5154c941c89e2948)] ?_
  decide +kernel

theorem step67005 : Forces 14 118 12 [1,7,5,0,10,0,3,0,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67006 : Forces 14 118 12 [1,7,5,11,10,0,3,0,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step67007 : Forces 14 118 12 [1,7,5,0,10,11,3,0,0,9,0,4,2] [] Required := by
  refine priced 10002 [(357,p 0x366ad4655290712830841478a41852082902),(1072,p 0x1b356a2a992838841858a41842082102),(714,p 0xb5ac9a2420e),(1786,p 0x4a52)] ?_
  decide +kernel

theorem step67008 : Forces 14 118 12 [1,7,5,0,10,0,3,11,0,9,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x366ad454a4a04a4e44831458a41842082102),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step168377 : Forces 14 118 15 [1,7,5,0,10,0,3,0,11,9,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step168378 : Forces 14 118 15 [1,7,5,14,10,0,3,0,11,9,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x366ad431692a520e4473143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step177737 : Forces 14 118 16 [1,7,5,0,10,14,3,0,11,9,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177738 : Forces 14 118 16 [1,7,5,15,10,14,3,0,11,9,0,4,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step183358 : Forces 14 118 17 [1,7,5,0,10,14,3,15,11,9,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183359 : Forces 14 118 17 [1,7,5,16,10,14,3,15,11,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step183360 : Forces 14 118 17 [1,7,5,0,10,14,3,15,11,9,16,4,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step177739 : Forces 14 118 16 [1,7,5,0,10,14,3,15,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step183358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177740 : Forces 14 118 16 [1,7,5,0,10,14,3,0,11,9,15,4,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step168379 : Forces 14 118 15 [1,7,5,0,10,14,3,0,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step177737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177739⟩, True.intro⟩, True.intro⟩, step177740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168380 : Forces 14 118 15 [1,7,5,0,10,0,3,14,11,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444731458a41842082102)] ?_
  decide +kernel

theorem step168381 : Forces 14 118 15 [1,7,5,0,10,0,3,0,11,9,14,4,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step150697 : Forces 14 118 14 [1,7,5,0,10,0,3,0,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step168377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168378⟩, True.intro⟩, step168379⟩, True.intro⟩, step168380⟩, True.intro⟩, True.intro⟩, step168381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113632 : Forces 14 118 13 [1,7,5,0,10,0,3,0,11,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step150697
  decide +kernel

theorem step67009 : Forces 14 118 12 [1,7,5,0,10,0,3,0,11,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step113632
  decide +kernel

theorem step67010 : Forces 14 118 12 [1,7,5,0,10,0,3,0,0,9,11,4,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35220 : Forces 14 118 11 [1,7,5,0,10,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step67005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67006⟩, True.intro⟩, step67007⟩, True.intro⟩, step67008⟩, step67009⟩, True.intro⟩, step67010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35221 : Forces 14 118 11 [1,7,5,0,0,10,3,0,0,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step35222 : Forces 14 118 11 [1,7,5,0,0,0,3,10,0,9,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step67011 : Forces 14 118 12 [1,7,5,0,0,0,3,0,10,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step67012 : Forces 14 118 12 [1,7,5,11,0,0,3,0,10,9,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4d11ca40a51852882942),(715,p 0x3662d44c941c89e2948)] ?_
  decide +kernel

theorem step67013 : Forces 14 118 12 [1,7,5,0,11,0,3,0,10,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e4c831478a41852082902),(1,p 0x366ad42d692a520e44731458a41842082102),(2,p 0x318c)] ?_
  decide +kernel

theorem step67014 : Forces 14 118 12 [1,7,5,0,0,11,3,0,10,9,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad435692a520e25062278c41852082902),(741,p 0x366ad42d69264a0e21061e58a41842082102),(1482,p 0x16b5912107162108),(740,p 0x294a)] ?_
  decide +kernel

theorem step67015 : Forces 14 118 12 [1,7,5,0,0,0,3,11,10,9,0,4,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a889e58841842082102)] ?_
  decide +kernel

theorem step67016 : Forces 14 118 12 [1,7,5,0,0,0,3,0,10,9,11,4,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a278a41852082902),(422,p 0x54a41c9a278a41852082902),(94,p 0x4c941c89e68841842082102),(235,p 0x4c941c89e58841842082102),(141,p 0x4c841c89e2108),(47,p 0x4c841c79a2108),(93,p 0x84207962108),(47,p 0x318c)] ?_
  decide +kernel

theorem step35223 : Forces 14 118 11 [1,7,5,0,0,0,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step67011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67012⟩, step67013⟩, step67014⟩, True.intro⟩, step67015⟩, True.intro⟩, True.intro⟩, step67016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35224 : Forces 14 118 11 [1,7,5,0,0,0,3,0,0,9,10,4,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c9a278a41852082902),(357,p 0x154c941c89e58841842082102),(358,p 0x5532507227962106)] ?_
  decide +kernel

theorem step18675 : Forces 14 118 10 [1,7,5,0,0,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step35218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35219⟩, step35220⟩, step35221⟩, True.intro⟩, step35222⟩, step35223⟩, True.intro⟩, step35224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18676 : Forces 14 118 10 [1,7,5,0,0,0,3,0,0,0,9,4,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step9536 : Forces 14 118 9 [1,7,5,0,0,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18670⟩, step18671⟩, step18672⟩, True.intro⟩, step18673⟩, step18674⟩, step18675⟩, step18676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4011 : Forces 14 118 8 [1,7,5,0,0,0,3,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9536
  decide +kernel

theorem step4012 : Forces 14 118 8 [1,0,5,7,0,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 10002 [(522,p 0x1b6db5ca41c9a2394818a3162882),(75,p 0x1b6d754941c89e314814a3122082),(299,p 0x1b6d554941c89e314814a3122082),(149,p 0xdb6aaa4a0e44f18a4122082),(74,p 0xdb6aa64a0e44f14a4122082),(224,p 0xdaaaa64a0e44d14a4122082),(75,p 0xdaaaa2420e3cd14a4122082),(75,p 0x36a92948f14a5122082)] ?_
  decide +kernel

end Pure14L118
