import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step720 : Forces 15 137 8 [1,3,0,0,0,0,5,0,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0xebaeb2b94839344f34518828c2),(2,p 0xebabaea9283913cd24418820c2),(2,p 0xeaeaaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step721 : Forces 15 137 8 [1,3,7,0,0,0,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(94,p 0x75d75d5cb41caa278e41872083902),(236,p 0x75d65754a41c89e58a41852082902),(189,p 0x75d65754941c89e58a41842082102),(283,p 0x75d5d74c941c89e58a41842082102),(660,p 0x7575d54c841c79a58841842082102),(189,p 0x6575d344841c7962108),(283,p 0x195d54c84207962108),(1745,p 0x65755321081a294a),(283,p 0x1755321081a294a)] ?_
  decide +kernel

theorem step722 : Forces 15 137 8 [1,3,0,7,0,0,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x75d75754a41c99e39482c518828c2),(1,p 0x75d65754a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step1863 : Forces 15 137 10 [1,3,0,0,7,0,5,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c990628f34518828c2),(2,p 0x75d5d754941c88e628d24418820c2),(2,p 0x7575554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3564 : Forces 15 137 11 [1,3,9,0,7,0,5,0,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4c831478c41852082902),(2,p 0x3aeaebaa4a0e44731468841842082102),(2,p 0x3abaaaa6420e3c63142108)] ?_
  decide +kernel

theorem step3565 : Forces 15 137 11 [1,3,9,10,7,0,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c99062873103186),(2,p 0x3aeaebaa4a0e4473143188),(2,p 0x1d5d555321071e318a)] ?_
  decide +kernel

theorem step3566 : Forces 15 137 11 [1,3,9,0,7,10,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(231,p 0x1d75d7572d0714830941478e41872083902),(307,p 0x1d75d655290712830941478e41872083902),(693,p 0x7575d54c841c2108),(692,p 0x75755544841c2108)] ?_
  decide +kernel

theorem step3567 : Forces 15 137 11 [1,3,9,0,7,0,5,10,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(77,p 0x1d75d64b4a05a4e54a31488e41872083902),(385,p 0x1d7595ca4a0524e4c831458a41852082902),(692,p 0x1d7595ca4a04a4e44831458a41852082902),(77,p 0xeaeaaa4a503c63142108),(1461,p 0x6575494a4318c)] ?_
  decide +kernel

theorem step8236 : Forces 15 137 12 [1,3,9,0,7,0,5,0,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8237 : Forces 15 137 12 [1,3,9,11,7,0,5,0,10,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8238 : Forces 15 137 12 [1,3,9,0,7,11,5,0,10,0,0,0,6,2] [] Required := by
  refine priced 10001 [(314,p 0xebae9ca4992d0716830a41498e41872083902),(235,p 0xebae9ca497290712830941478e41872083902),(588,p 0x3abaa52924c841c2108),(1334,p 0x325ad6)] ?_
  decide +kernel

theorem step8239 : Forces 15 137 12 [1,3,9,0,7,0,5,11,10,0,0,0,6,2] [] Required := by
  refine priced 10001 [(615,p 0xebad98a48b520528e4c931468a41852082902),(462,p 0xebac96a48a520528e4c831468a41852082902),(154,p 0x3abaa52923c63142108),(154,p 0x3abaa52923463142108),(307,p 0x325ad6)] ?_
  decide +kernel

theorem step35263 : Forces 15 137 15 [1,3,9,0,7,0,5,0,10,11,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step35264 : Forces 15 137 15 [1,3,9,14,7,0,5,0,10,11,0,0,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step35265 : Forces 15 137 15 [1,3,9,0,7,14,5,0,10,11,0,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step35266 : Forces 15 137 15 [1,3,9,0,7,0,5,14,10,11,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1d74c5a85ad24c831468a41852082902),(1,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step38472 : Forces 15 137 16 [1,3,9,0,7,0,5,0,10,11,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step38473 : Forces 15 137 16 [1,3,9,15,7,0,5,0,10,11,14,0,6,2] [] Required := by
  refine collision 0 5 8 11 35 ?_
  decide +kernel

theorem step38474 : Forces 15 137 16 [1,3,9,0,7,15,5,0,10,11,14,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a1cc4972d0714830941478e41872083902),(3,p 0xc6304210)] ?_
  decide +kernel

theorem step38475 : Forces 15 137 16 [1,3,9,0,7,0,5,15,10,11,14,0,6,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step38476 : Forces 15 137 16 [1,3,9,0,7,0,5,0,10,11,14,15,6,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step35267 : Forces 15 137 15 [1,3,9,0,7,0,5,0,10,11,14,0,6,2] [] Required := by
  refine splitGap ?_ step38472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38473⟩, True.intro⟩, step38474⟩, True.intro⟩, step38475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38477 : Forces 15 137 16 [1,3,9,0,7,0,5,0,10,11,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c831478c41852082902),(2,p 0x3a5ad42d692a4a0e44731468841842082102),(2,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step38478 : Forces 15 137 16 [1,3,9,15,7,0,5,0,10,11,0,14,6,2] [] Required := by
  refine collision 3 5 11 14 22 ?_
  decide +kernel

theorem step38479 : Forces 15 137 16 [1,3,9,0,7,15,5,0,10,11,0,14,6,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step38480 : Forces 15 137 16 [1,3,9,0,7,0,5,15,10,11,0,14,6,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step40382 : Forces 15 137 17 [1,3,9,0,7,0,5,0,10,11,15,14,6,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step40383 : Forces 15 137 17 [1,3,9,16,7,0,5,0,10,11,15,14,6,2] [] Required := by
  refine collision 1 5 10 13 35 ?_
  decide +kernel

theorem step40384 : Forces 15 137 17 [1,3,9,0,7,16,5,0,10,11,15,14,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step40385 : Forces 15 137 17 [1,3,9,0,7,0,5,16,10,11,15,14,6,2] [] Required := by
  refine collision 7 10 10 14 37 ?_
  decide +kernel

theorem step38481 : Forces 15 137 16 [1,3,9,0,7,0,5,0,10,11,15,14,6,2] [] Required := by
  refine splitGap ?_ step40382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40383⟩, True.intro⟩, step40384⟩, True.intro⟩, step40385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35268 : Forces 15 137 15 [1,3,9,0,7,0,5,0,10,11,0,14,6,2] [] Required := by
  refine splitGap ?_ step38477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38478⟩, True.intro⟩, step38479⟩, True.intro⟩, step38480⟩, True.intro⟩, True.intro⟩, step38481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28659 : Forces 15 137 14 [1,3,9,0,7,0,5,0,10,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step35263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35264⟩, True.intro⟩, step35265⟩, True.intro⟩, step35266⟩, True.intro⟩, True.intro⟩, step35267⟩, step35268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17277 : Forces 15 137 13 [1,3,9,0,7,0,5,0,10,11,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28659
  decide +kernel

theorem step8240 : Forces 15 137 12 [1,3,9,0,7,0,5,0,10,11,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17277
  decide +kernel

theorem step8241 : Forces 15 137 12 [1,3,9,0,7,0,5,0,10,0,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc5992d492a4a0e44831468a41852082902),(2,p 0x318c14a508420318c),(1,p 0x5294)] ?_
  decide +kernel

theorem step8242 : Forces 15 137 12 [1,3,9,0,7,0,5,0,10,0,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1084063182108)] ?_
  decide +kernel

theorem step3568 : Forces 15 137 11 [1,3,9,0,7,0,5,0,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8237⟩, True.intro⟩, step8238⟩, True.intro⟩, step8239⟩, True.intro⟩, step8240⟩, step8241⟩, step8242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3569 : Forces 15 137 11 [1,3,9,0,7,0,5,0,0,10,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8baa520e4c831478a41852082902),(1,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step3570 : Forces 15 137 11 [1,3,9,0,7,0,5,0,0,0,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x1d398b3acae520e4c831478c41852082902),(1,p 0x1d398b32baa4a0e44831468a41852082902),(3,p 0x18c6154c8420318c)] ?_
  decide +kernel

theorem step3571 : Forces 15 137 11 [1,3,9,0,7,0,5,0,0,0,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0xeb6baa4a0e44731468a41852082902),(1,p 0xbaaaa6420e3c63142108),(1,p 0x5d54c8420318c)] ?_
  decide +kernel

theorem step1864 : Forces 15 137 10 [1,3,9,0,7,0,5,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3565⟩, True.intro⟩, step3566⟩, True.intro⟩, step3567⟩, step3568⟩, step3569⟩, step3570⟩, step3571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1865 : Forces 15 137 10 [1,3,0,9,7,0,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(313,p 0x3aebabaa520e4c731439882c518828c2),(312,p 0x3aeb6baa520e4c731439882c518828c2),(313,p 0x3aeb6baa520e4c731439882c418820c2),(312,p 0x3aeb2baa520e4c731439882c418820c2)] ?_
  decide +kernel

theorem step1866 : Forces 15 137 10 [1,3,0,0,7,9,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(513,p 0x3aebaeae5a0e29061282913c718838c2),(513,p 0x1d757553210710830b1c318818c2),(256,p 0xeaeaaa99083891c318818c2)] ?_
  decide +kernel

theorem step1867 : Forces 15 137 10 [1,3,0,0,7,0,5,9,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(103,p 0x3aebac96940a49c992628f2c518828c2),(359,p 0x3aebab96940a49c992628f2c518828c2),(102,p 0x3aebab94940a49c992628d2c518828c2),(359,p 0x3aebab94940a49c990628d2c518828c2),(103,p 0x3aeb2b94940949c990628d2c518828c2),(51,p 0x3acaea92940949c78c628b1c318818c2),(51,p 0x1d6555494a078c62891c318818c2),(103,p 0x1d5d55494a078c62891c318818c2),(51,p 0x1d5d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step3572 : Forces 15 137 11 [1,3,0,0,7,0,5,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8243 : Forces 15 137 12 [1,3,10,0,7,0,5,0,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8244 : Forces 15 137 12 [1,3,10,11,7,0,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8245 : Forces 15 137 12 [1,3,10,0,7,11,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xebae98a495290712830941478e41872083902),(6,p 0x195ca5284210)] ?_
  decide +kernel

theorem step8246 : Forces 15 137 12 [1,3,10,0,7,0,5,11,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(615,p 0xebad98a48b520528e4c931468a41852082902),(462,p 0xebac96a48a520528e4c831468a41852082902),(154,p 0x3abaa52923c63142108),(154,p 0x3abaa52923463142108),(307,p 0x325ad6)] ?_
  decide +kernel

theorem step17278 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17279 : Forces 15 137 13 [1,3,10,12,7,0,5,0,9,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17280 : Forces 15 137 13 [1,3,10,0,7,12,5,0,9,11,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17281 : Forces 15 137 13 [1,3,10,0,7,0,5,12,9,11,0,0,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x3ae9ab50b5a45ad04c831468a41852082902),(526,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step17282 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,11,12,0,6,2] [] Required := by
  refine priced 10000 [(303,p 0x74e62c731439892e5a0e54931478e41862083102),(152,p 0x74e62c731431892e520e4c831478c41852082902),(454,p 0x74e62c731431892e520e4c831468a41852082902),(303,p 0xc630318c)] ?_
  decide +kernel

theorem step17283 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,11,0,12,6,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step8247 : Forces 15 137 12 [1,3,10,0,7,0,5,0,9,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step17278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17279⟩, True.intro⟩, step17280⟩, True.intro⟩, step17281⟩, True.intro⟩, True.intro⟩, step17282⟩, step17283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17284 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17285 : Forces 15 137 13 [1,3,10,12,7,0,5,0,9,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step17286 : Forces 15 137 13 [1,3,10,0,7,12,5,0,9,0,11,0,6,2] [] Required := by
  refine priced 9999 [(517,p 0x74e62ce9ca4972d0714830941478e41872083902),(86,p 0x74e62cc96a495250712830841478a41852082902),(604,p 0x1d318b2a52924c841c2108),(259,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step17287 : Forces 15 137 13 [1,3,10,0,7,0,5,12,9,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x74e62ce98a48b520528e4c931468a41852082902),(555,p 0x74e62cc96a48a520528e4c831468a41852082902),(556,p 0xc630318c)] ?_
  decide +kernel

theorem step17288 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,12,11,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17289 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,0,11,12,6,2] [] Required := by
  refine priced 10002 [(385,p 0x1d31492e520e4c931478a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(385,p 0x17294926420e3c73142108)] ?_
  decide +kernel

theorem step8248 : Forces 15 137 12 [1,3,10,0,7,0,5,0,9,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step17284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17285⟩, True.intro⟩, step17286⟩, True.intro⟩, step17287⟩, True.intro⟩, step17288⟩, True.intro⟩, step17289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17290 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c831478c41852082902),(2,p 0x7572d492a4a0e44731468841842082102),(2,p 0x5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step17291 : Forces 15 137 13 [1,3,10,12,7,0,5,0,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step17292 : Forces 15 137 13 [1,3,10,0,7,12,5,0,9,0,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step17293 : Forces 15 137 13 [1,3,10,0,7,0,5,12,9,0,0,11,6,2] [] Required := by
  refine collision 6 8 11 13 17 ?_
  decide +kernel

theorem step17294 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,12,0,11,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831478a41852082902),(477,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17295 : Forces 15 137 13 [1,3,10,0,7,0,5,0,9,0,12,11,6,2] [] Required := by
  refine priced 10002 [(385,p 0x1d31492e520e4c931478a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(385,p 0x17294926420e3c73142108)] ?_
  decide +kernel

theorem step8249 : Forces 15 137 12 [1,3,10,0,7,0,5,0,9,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step17290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17291⟩, True.intro⟩, step17292⟩, True.intro⟩, step17293⟩, True.intro⟩, step17294⟩, step17295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3573 : Forces 15 137 11 [1,3,10,0,7,0,5,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8244⟩, True.intro⟩, step8245⟩, True.intro⟩, step8246⟩, True.intro⟩, step8247⟩, step8248⟩, step8249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3574 : Forces 15 137 11 [1,3,0,10,7,0,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0x1d75d31492e520e4c8314398834518828c2),(257,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step3575 : Forces 15 137 11 [1,3,0,0,7,10,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 9999 [(476,p 0x1d75d39492e5a0e29061482913c718838c2),(238,p 0x75b5ca524990838b1c318818c2),(476,p 0x7595ca524990838b1c318818c2),(239,p 0x1d64a528990838b1c318818c2)] ?_
  decide +kernel

theorem step3576 : Forces 15 137 11 [1,3,0,0,7,0,5,10,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(659,p 0x1d75d314916a40a51c992628f2c518828c2),(110,p 0x1d7592d4914a40a51c990628d2c518828c2),(110,p 0x1d7592d4914a40a51c890628d2c518828c2),(110,p 0xebac96a48a520890628d2c518828c2),(110,p 0x75954a52478c628b1c318818c2),(110,p 0x75754a52478c62891c318818c2),(110,p 0x1d5ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step8250 : Forces 15 137 12 [1,3,0,0,7,0,5,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17296 : Forces 15 137 13 [1,3,11,0,7,0,5,0,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17297 : Forces 15 137 13 [1,3,11,12,7,0,5,0,9,10,0,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17298 : Forces 15 137 13 [1,3,11,0,7,12,5,0,9,10,0,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17299 : Forces 15 137 13 [1,3,11,0,7,0,5,12,9,10,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x75d396a1cb48b5a05ace54a31478e41862083102),(4,p 0x3ae9cb50b5a45ad04c831468a41852082902),(2,p 0x1d74c5a85ad244831468a41852082902),(6,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step17300 : Forces 15 137 13 [1,3,11,0,7,0,5,0,9,10,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17301 : Forces 15 137 13 [1,3,11,0,7,0,5,0,9,10,0,12,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831478a41852082902),(477,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step8251 : Forces 15 137 12 [1,3,11,0,7,0,5,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step17296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17297⟩, True.intro⟩, step17298⟩, True.intro⟩, step17299⟩, True.intro⟩, True.intro⟩, step17300⟩, step17301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8252 : Forces 15 137 12 [1,3,0,11,7,0,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d431692e520e4c8314398834518828c2),(434,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step8253 : Forces 15 137 12 [1,3,0,0,7,11,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8254 : Forces 15 137 12 [1,3,0,0,7,0,5,11,9,10,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x75d396a18b48b5a0992628f2c518828c2),(323,p 0x3ae9ab50b5a4990628d2c518828c2),(322,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step8255 : Forces 15 137 12 [1,3,0,0,7,0,5,0,9,10,11,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8256 : Forces 15 137 12 [1,3,0,0,7,0,5,0,9,10,0,11,6,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step3577 : Forces 15 137 11 [1,3,0,0,7,0,5,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8251⟩, step8252⟩, True.intro⟩, step8253⟩, True.intro⟩, step8254⟩, True.intro⟩, True.intro⟩, step8255⟩, step8256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8257 : Forces 15 137 12 [1,3,0,0,7,0,5,0,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17302 : Forces 15 137 13 [1,3,11,0,7,0,5,0,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17303 : Forces 15 137 13 [1,3,11,12,7,0,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step17304 : Forces 15 137 13 [1,3,11,0,7,12,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x74e62ce9ca4972d0714830941488e41872083902),(238,p 0x3a73165ca524992838841858841842082102),(715,p 0x1d318b2e52924c841c2108)] ?_
  decide +kernel

theorem step17305 : Forces 15 137 13 [1,3,11,0,7,0,5,12,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62ce98a48b520528e4c931478a41852082902),(286,p 0x3a731664b52452904c831468a41852082902),(143,p 0x1d398b2e52923c73142908)] ?_
  decide +kernel

theorem step17306 : Forces 15 137 13 [1,3,11,0,7,0,5,0,9,12,10,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17307 : Forces 15 137 13 [1,3,11,0,7,0,5,0,9,0,10,12,6,2] [] Required := by
  refine priced 10002 [(385,p 0x1d31492e520e4c931478a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(385,p 0x17294926420e3c73142108)] ?_
  decide +kernel

theorem step8258 : Forces 15 137 12 [1,3,11,0,7,0,5,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17303⟩, True.intro⟩, step17304⟩, True.intro⟩, step17305⟩, True.intro⟩, step17306⟩, True.intro⟩, step17307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8259 : Forces 15 137 12 [1,3,0,11,7,0,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 1667 [(145,p 0xe9cc59d31492e520e4c8314398834518828c2),(24,p 0xe9cc5972949264a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step8260 : Forces 15 137 12 [1,3,0,0,7,11,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 5002 [(149,p 0xe9cc59d39492e5a0e29061282913c718838c2),(119,p 0xe9cc59d39492e5a0e290612828f3c618830c2),(238,p 0x74e62cb94a493250710830b24318818c2),(89,p 0x3a63165ca52489083891c318818c2)] ?_
  decide +kernel

theorem step8261 : Forces 15 137 12 [1,3,0,0,7,0,5,11,9,0,10,0,6,2] [] Required := by
  refine priced 10003 [(712,p 0xe9cc59d314916a40a51c992628f2c518828c2),(135,p 0xe9cc5992d4914a40a51c992628f2c518828c2),(102,p 0x74e62cc96a48a520890628d2c518828c2),(204,p 0x3a73165ca52478e628b24318818c2)] ?_
  decide +kernel

theorem step8262 : Forces 15 137 12 [1,3,0,0,7,0,5,0,9,11,10,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8263 : Forces 15 137 12 [1,3,0,0,7,0,5,0,9,0,10,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0x3a62925ca41c990628f34518828c2),(715,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step3578 : Forces 15 137 11 [1,3,0,0,7,0,5,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8258⟩, step8259⟩, True.intro⟩, step8260⟩, True.intro⟩, step8261⟩, True.intro⟩, step8262⟩, True.intro⟩, step8263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3579 : Forces 15 137 11 [1,3,0,0,7,0,5,0,9,0,0,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0xeba629254a41c990628f2c518828c2),(834,p 0xcaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step1868 : Forces 15 137 10 [1,3,0,0,7,0,5,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3573⟩, step3574⟩, True.intro⟩, step3575⟩, True.intro⟩, step3576⟩, True.intro⟩, step3577⟩, step3578⟩, step3579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3580 : Forces 15 137 11 [1,3,0,0,7,0,5,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8264 : Forces 15 137 12 [1,3,10,0,7,0,5,0,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step8265 : Forces 15 137 12 [1,3,10,11,7,0,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step8266 : Forces 15 137 12 [1,3,10,0,7,11,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 10000 [(65,p 0xeba72d475b2d0714830a41488e41862083102),(65,p 0xeba72d4757290714830a41488e41862083102),(65,p 0xeba72d4757290714830a41488c41862083102),(519,p 0xeba72d4657290712830841478c41852082902),(130,p 0x3ab96b5154c841c2908),(520,p 0x3ab96b51544841c2908),(130,p 0x3ab96b51544841c2108)] ?_
  decide +kernel

theorem step8267 : Forces 15 137 12 [1,3,10,0,7,0,5,11,0,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xeba62d45ca4a0524e44831468a41852082902),(2,p 0xc96b5894a4318c)] ?_
  decide +kernel

theorem step17308 : Forces 15 137 13 [1,3,10,0,7,0,5,0,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17309 : Forces 15 137 13 [1,3,10,12,7,0,5,0,11,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17310 : Forces 15 137 13 [1,3,10,0,7,12,5,0,11,9,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17311 : Forces 15 137 13 [1,3,10,0,7,0,5,12,11,9,0,0,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x3ae9ab50b5a45ad04c831468a41852082902),(526,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step17312 : Forces 15 137 13 [1,3,10,0,7,0,5,0,11,9,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17313 : Forces 15 137 13 [1,3,10,0,7,0,5,0,11,9,0,12,6,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step8268 : Forces 15 137 12 [1,3,10,0,7,0,5,0,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step17308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17309⟩, True.intro⟩, step17310⟩, True.intro⟩, step17311⟩, True.intro⟩, True.intro⟩, step17312⟩, step17313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8269 : Forces 15 137 12 [1,3,10,0,7,0,5,0,0,9,11,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step8270 : Forces 15 137 12 [1,3,10,0,7,0,5,0,0,9,0,11,6,2] [] Required := by
  refine priced 9999 [(476,p 0x74e5a8caa520e44831478a41852082902),(476,p 0x74e5a8baa520e44831468a41852082902),(477,p 0xb5acaa6420e3c63142108),(476,p 0xb5acaa2420e3c63142108)] ?_
  decide +kernel

theorem step3581 : Forces 15 137 11 [1,3,10,0,7,0,5,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8265⟩, True.intro⟩, step8266⟩, True.intro⟩, step8267⟩, step8268⟩, True.intro⟩, step8269⟩, step8270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3582 : Forces 15 137 11 [1,3,0,10,7,0,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step3583 : Forces 15 137 11 [1,3,0,0,7,10,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(236,p 0x1d74e5a8eae5a0e29061482913c718838c2),(141,p 0x1d74e5a8eae520e250612828f34618830c2),(95,p 0x1d74e5a8cae520e250610828f34518828c2),(188,p 0x1d74e5a8baa520e250610828f2c518828c2),(519,p 0xeb25ad4553210710830b1c318818c2),(189,p 0x1d64b5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step3584 : Forces 15 137 11 [1,3,0,0,7,0,5,10,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(513,p 0x1d74e5a8b96940a49c992628f2c518828c2),(513,p 0x1d74e5a8b94940a49c990628d2c518828c2),(256,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step8271 : Forces 15 137 12 [1,3,0,0,7,0,5,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17314 : Forces 15 137 13 [1,3,11,0,7,0,5,0,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17315 : Forces 15 137 13 [1,3,11,12,7,0,5,0,10,9,0,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17316 : Forces 15 137 13 [1,3,11,0,7,12,5,0,10,9,0,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17317 : Forces 15 137 13 [1,3,11,0,7,0,5,12,10,9,0,0,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x3ae9ab50b5a45ad04c831468a41852082902),(526,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step17318 : Forces 15 137 13 [1,3,11,0,7,0,5,0,10,9,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17319 : Forces 15 137 13 [1,3,11,0,7,0,5,0,10,9,0,12,6,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831478a41852082902),(477,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step8272 : Forces 15 137 12 [1,3,11,0,7,0,5,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step17314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17315⟩, True.intro⟩, step17316⟩, True.intro⟩, step17317⟩, True.intro⟩, True.intro⟩, step17318⟩, step17319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8273 : Forces 15 137 12 [1,3,0,11,7,0,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0xeba72d431692e520e4c8314398834518828c2),(434,p 0xe96b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step8274 : Forces 15 137 12 [1,3,0,0,7,11,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8275 : Forces 15 137 12 [1,3,0,0,7,0,5,11,10,9,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x75d396a18b48b5a0992628f2c518828c2),(323,p 0x3ae9ab50b5a4990628d2c518828c2),(322,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step8276 : Forces 15 137 12 [1,3,0,0,7,0,5,0,10,9,11,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8277 : Forces 15 137 12 [1,3,0,0,7,0,5,0,10,9,0,11,6,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step3585 : Forces 15 137 11 [1,3,0,0,7,0,5,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8272⟩, step8273⟩, True.intro⟩, step8274⟩, True.intro⟩, step8275⟩, True.intro⟩, True.intro⟩, step8276⟩, step8277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3586 : Forces 15 137 11 [1,3,0,0,7,0,5,0,0,9,10,0,6,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195ca41c990628f34518828c2),(434,p 0x1cc6154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step3587 : Forces 15 137 11 [1,3,0,0,7,0,5,0,0,9,0,10,6,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb51954a41c990628f2c518828c2),(477,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step1869 : Forces 15 137 10 [1,3,0,0,7,0,5,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3581⟩, step3582⟩, True.intro⟩, step3583⟩, True.intro⟩, step3584⟩, step3585⟩, True.intro⟩, step3586⟩, step3587⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
