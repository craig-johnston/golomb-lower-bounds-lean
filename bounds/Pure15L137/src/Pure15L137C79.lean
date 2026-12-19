import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4626 : Forces 15 137 11 [1,3,0,0,6,0,8,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96940a49c990628f34518828c2),(2,p 0x3aeaeb94940949c88e628d24418820c2),(2,p 0x1d5d55494a078c62891c318818c2)] ?_
  decide +kernel

theorem step4627 : Forces 15 137 11 [1,3,10,0,6,0,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x1d7595ca4a0524e4c831468a41852082902),(588,p 0x1d7595ca4a04a4e44831458a41852082902),(1765,p 0x6575494a4318c)] ?_
  decide +kernel

theorem step4628 : Forces 15 137 11 [1,3,0,10,6,0,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 98 [(1,p 0x1d75d64b4a0524e4c9314418834518828c2),(6,p 0x1d75d64b4a0524e4c8314398834518828c2),(1,p 0x1d7595ca4a0524e4c8314398834518828c2),(2,p 0x1d7595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step4629 : Forces 15 137 11 [1,3,0,0,6,10,8,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step10176 : Forces 15 137 12 [1,3,0,0,6,0,8,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step10177 : Forces 15 137 12 [1,3,11,0,6,0,8,9,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebad96a48b520528e4c931468a41852082902),(526,p 0x3ab94a5063182108)] ?_
  decide +kernel

theorem step10178 : Forces 15 137 12 [1,3,0,11,6,0,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step10179 : Forces 15 137 12 [1,3,0,0,6,11,8,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step10180 : Forces 15 137 12 [1,3,0,0,6,0,8,9,10,11,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x75d396a16b48b5a0992628f2c518828c2),(476,p 0x75d396a16b48b5a0990628d2c518828c2),(477,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step10181 : Forces 15 137 12 [1,3,0,0,6,0,8,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(645,p 0xe9cc59b2d4916a40a51c990628d2c518828c2),(322,p 0x3a73165ca52488e628b24318818c2)] ?_
  decide +kernel

theorem step10182 : Forces 15 137 12 [1,3,0,0,6,0,8,9,10,0,0,11,5,2] [] Required := by
  refine priced 9999 [(476,p 0x75d314916a40a51c992628f2c518828c2),(476,p 0x75b2d4914a40a51c990628d2c518828c2),(477,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step4630 : Forces 15 137 11 [1,3,0,0,6,0,8,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10177⟩, step10178⟩, True.intro⟩, step10179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10180⟩, step10181⟩, step10182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4631 : Forces 15 137 11 [1,3,0,0,6,0,8,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step4632 : Forces 15 137 11 [1,3,0,0,6,0,8,9,0,0,10,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1d398b3ab96940a49c992628f2c518828c2),(1,p 0x1d398b3ab96940a49c990628d2c518828c2),(1,p 0x1d398b36b94940a49c990628d2c518828c2),(1,p 0x1d398b2ea92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step4633 : Forces 15 137 11 [1,3,0,0,6,0,8,9,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step2251 : Forces 15 137 10 [1,3,0,0,6,0,8,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4627⟩, step4628⟩, True.intro⟩, step4629⟩, True.intro⟩, True.intro⟩, step4630⟩, step4631⟩, step4632⟩, step4633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4634 : Forces 15 137 11 [1,3,0,0,6,0,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10183 : Forces 15 137 12 [1,3,10,0,6,0,8,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step10184 : Forces 15 137 12 [1,3,10,11,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step10185 : Forces 15 137 12 [1,3,10,0,6,11,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a497290712830941478c41862083102),(370,p 0x3ab94a5084202108),(1482,p 0x195ca5284210)] ?_
  decide +kernel

theorem step10186 : Forces 15 137 12 [1,3,10,0,6,0,8,11,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebac96a48a520528e4c831468a41852082902),(1,p 0x195ca528318c),(1,p 0xcae5294)] ?_
  decide +kernel

theorem step19396 : Forces 15 137 13 [1,3,10,0,6,0,8,0,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19397 : Forces 15 137 13 [1,3,10,12,6,0,8,0,9,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19398 : Forces 15 137 13 [1,3,10,0,6,12,8,0,9,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19399 : Forces 15 137 13 [1,3,10,0,6,0,8,12,9,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step38764 : Forces 15 137 16 [1,3,10,0,6,0,8,0,9,11,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step38765 : Forces 15 137 16 [1,3,10,15,6,0,8,0,9,11,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863125ca41c99062873103186),(2,p 0x1d398b2a4a0e4473143188),(2,p 0x1cc61321071e318a)] ?_
  decide +kernel

theorem step38766 : Forces 15 137 16 [1,3,10,0,6,15,8,0,9,11,12,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step38767 : Forces 15 137 16 [1,3,10,0,6,0,8,15,9,11,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step38768 : Forces 15 137 16 [1,3,10,0,6,0,8,0,9,11,12,15,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step35957 : Forces 15 137 15 [1,3,10,0,6,0,8,0,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step38764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38765⟩, True.intro⟩, step38766⟩, True.intro⟩, step38767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29750 : Forces 15 137 14 [1,3,10,0,6,0,8,0,9,11,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35957
  decide +kernel

theorem step19400 : Forces 15 137 13 [1,3,10,0,6,0,8,0,9,11,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29750
  decide +kernel

theorem step19401 : Forces 15 137 13 [1,3,10,0,6,0,8,0,9,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step10187 : Forces 15 137 12 [1,3,10,0,6,0,8,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step19396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19397⟩, True.intro⟩, step19398⟩, True.intro⟩, step19399⟩, True.intro⟩, True.intro⟩, step19400⟩, step19401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19402 : Forces 15 137 13 [1,3,10,0,6,0,8,0,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19403 : Forces 15 137 13 [1,3,10,12,6,0,8,0,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step38769 : Forces 15 137 16 [1,3,10,0,6,12,8,0,9,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step38770 : Forces 15 137 16 [1,3,10,15,6,12,8,0,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step38771 : Forces 15 137 16 [1,3,10,0,6,12,8,15,9,0,11,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0xe9cc59d314916a40a51c78c41862083102),(454,p 0x74e62cc96a48a52068a41852082902),(2273,p 0xc6305294)] ?_
  decide +kernel

theorem step38772 : Forces 15 137 16 [1,3,10,0,6,12,8,0,9,15,11,0,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step38773 : Forces 15 137 16 [1,3,10,0,6,12,8,0,9,0,11,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step35958 : Forces 15 137 15 [1,3,10,0,6,12,8,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step38769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38771⟩, True.intro⟩, step38772⟩, True.intro⟩, step38773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29751 : Forces 15 137 14 [1,3,10,0,6,12,8,0,9,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35958
  decide +kernel

theorem step19404 : Forces 15 137 13 [1,3,10,0,6,12,8,0,9,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29751
  decide +kernel

theorem step38774 : Forces 15 137 16 [1,3,10,0,6,0,8,12,9,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step38775 : Forces 15 137 16 [1,3,10,15,6,0,8,12,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38776 : Forces 15 137 16 [1,3,10,0,6,15,8,12,9,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step40614 : Forces 15 137 17 [1,3,10,0,6,0,8,12,9,15,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step40615 : Forces 15 137 17 [1,3,10,16,6,0,8,12,9,15,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step40616 : Forces 15 137 17 [1,3,10,0,6,16,8,12,9,15,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step40617 : Forces 15 137 17 [1,3,10,0,6,0,8,12,9,15,11,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step38777 : Forces 15 137 16 [1,3,10,0,6,0,8,12,9,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step40614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40615⟩, True.intro⟩, step40616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38778 : Forces 15 137 16 [1,3,10,0,6,0,8,12,9,0,11,15,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step35959 : Forces 15 137 15 [1,3,10,0,6,0,8,12,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step38774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38775⟩, True.intro⟩, step38776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38777⟩, True.intro⟩, step38778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29752 : Forces 15 137 14 [1,3,10,0,6,0,8,12,9,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35959
  decide +kernel

theorem step19405 : Forces 15 137 13 [1,3,10,0,6,0,8,12,9,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29752
  decide +kernel

theorem step38779 : Forces 15 137 16 [1,3,10,0,6,0,8,0,9,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step38780 : Forces 15 137 16 [1,3,10,15,6,0,8,0,9,12,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38781 : Forces 15 137 16 [1,3,10,0,6,15,8,0,9,12,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step38782 : Forces 15 137 16 [1,3,10,0,6,0,8,15,9,12,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step40618 : Forces 15 137 17 [1,3,10,0,6,0,8,0,9,12,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step40619 : Forces 15 137 17 [1,3,10,16,6,0,8,0,9,12,11,15,5,2] [] Required := by
  refine collision 3 5 11 14 22 ?_
  decide +kernel

theorem step40620 : Forces 15 137 17 [1,3,10,0,6,16,8,0,9,12,11,15,5,2] [] Required := by
  refine collision 4 6 11 14 22 ?_
  decide +kernel

theorem step40621 : Forces 15 137 17 [1,3,10,0,6,0,8,16,9,12,11,15,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step38783 : Forces 15 137 16 [1,3,10,0,6,0,8,0,9,12,11,15,5,2] [] Required := by
  refine splitGap ?_ step40618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40619⟩, True.intro⟩, step40620⟩, True.intro⟩, step40621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35960 : Forces 15 137 15 [1,3,10,0,6,0,8,0,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step38779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38780⟩, True.intro⟩, step38781⟩, True.intro⟩, step38782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29753 : Forces 15 137 14 [1,3,10,0,6,0,8,0,9,12,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35960
  decide +kernel

theorem step19406 : Forces 15 137 13 [1,3,10,0,6,0,8,0,9,12,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29753
  decide +kernel

theorem step19407 : Forces 15 137 13 [1,3,10,0,6,0,8,0,9,0,11,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x1d2d492a4a0e44731458a41852082902),(2,p 0x172949264a0e3c731458a41842082102),(6,p 0x14a508420318c)] ?_
  decide +kernel

theorem step10188 : Forces 15 137 12 [1,3,10,0,6,0,8,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19403⟩, True.intro⟩, step19404⟩, True.intro⟩, step19405⟩, True.intro⟩, step19406⟩, True.intro⟩, step19407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10189 : Forces 15 137 12 [1,3,10,0,6,0,8,0,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1084063182108)] ?_
  decide +kernel

theorem step4635 : Forces 15 137 11 [1,3,10,0,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10184⟩, True.intro⟩, step10185⟩, True.intro⟩, step10186⟩, True.intro⟩, step10187⟩, step10188⟩, step10189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4636 : Forces 15 137 11 [1,3,0,10,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d75931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step4637 : Forces 15 137 11 [1,3,0,0,6,10,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(204,p 0x1d75d39492e5a0e29061282913c618830c2),(408,p 0x1d75d31492e520e250612828f34618830c2),(102,p 0xebab94a493250710830b1c318818c2),(715,p 0x7595ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step10190 : Forces 15 137 12 [1,3,0,0,6,0,8,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19408 : Forces 15 137 13 [1,3,11,0,6,0,8,10,9,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step19409 : Forces 15 137 13 [1,3,11,12,6,0,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step19410 : Forces 15 137 13 [1,3,11,0,6,12,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19411 : Forces 15 137 13 [1,3,11,0,6,0,8,10,9,12,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x3ae9cb50b5a45ad04c931468a41852082902),(357,p 0x1d74c5a85ad24c831468a41852082902),(179,p 0x3a5ad63c63142108),(179,p 0xe96b5863182108)] ?_
  decide +kernel

theorem step29754 : Forces 15 137 14 [1,3,11,0,6,0,8,10,9,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29755 : Forces 15 137 14 [1,3,11,13,6,0,8,10,9,0,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29756 : Forces 15 137 14 [1,3,11,0,6,13,8,10,9,0,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step29757 : Forces 15 137 14 [1,3,11,0,6,0,8,10,9,13,12,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73144c831478a41852082902),(702,p 0x74e62c73144c831468a41852082902),(175,p 0x73183c63142108),(702,p 0x318c)] ?_
  decide +kernel

theorem step29758 : Forces 15 137 14 [1,3,11,0,6,0,8,10,9,0,12,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step19412 : Forces 15 137 13 [1,3,11,0,6,0,8,10,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step29754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29755⟩, True.intro⟩, step29756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29757⟩, True.intro⟩, step29758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19413 : Forces 15 137 13 [1,3,11,0,6,0,8,10,9,0,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10191 : Forces 15 137 12 [1,3,11,0,6,0,8,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step19408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19409⟩, True.intro⟩, step19410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19411⟩, step19412⟩, step19413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10192 : Forces 15 137 12 [1,3,0,11,6,0,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xebae98a48b520528e4c8314398834518828c2),(257,p 0xebab96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10193 : Forces 15 137 12 [1,3,0,0,6,11,8,10,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step10194 : Forces 15 137 12 [1,3,0,0,6,0,8,10,9,11,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x75d396a18b48b5a0992628f2c518828c2),(247,p 0x75d396a16b48b5a0990628d2c518828c2),(247,p 0x3ae98b50b5a4990628d2c518828c2),(247,p 0x74b5ac78c628b1c318818c2),(123,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step19414 : Forces 15 137 13 [1,3,0,0,6,0,8,10,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29759 : Forces 15 137 14 [1,3,12,0,6,0,8,10,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29760 : Forces 15 137 14 [1,3,12,13,6,0,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29761 : Forces 15 137 14 [1,3,12,0,6,13,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step29762 : Forces 15 137 14 [1,3,12,0,6,0,8,10,9,13,11,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73144c831478a41852082902),(702,p 0x74e62c73144c831468a41852082902),(175,p 0x73183c63142108),(702,p 0x318c)] ?_
  decide +kernel

theorem step29763 : Forces 15 137 14 [1,3,12,0,6,0,8,10,9,0,11,13,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step19415 : Forces 15 137 13 [1,3,12,0,6,0,8,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step29759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29760⟩, True.intro⟩, step29761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29762⟩, True.intro⟩, step29763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19416 : Forces 15 137 13 [1,3,0,12,6,0,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step19417 : Forces 15 137 13 [1,3,0,0,6,12,8,10,9,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step19418 : Forces 15 137 13 [1,3,0,0,6,0,8,10,9,12,11,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x1d398b1cc50e624992628f34618830c2),(454,p 0x1d398b1cc50c624992628f34518828c2),(182,p 0x1d398b1cc50c624990628d2c518828c2),(182,p 0xe9cc58c628890628d2c518828c2),(182,p 0x74c62c78e628b1c318818c2),(182,p 0xe63068c62891c318818c2)] ?_
  decide +kernel

theorem step19419 : Forces 15 137 13 [1,3,0,0,6,0,8,10,9,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10195 : Forces 15 137 12 [1,3,0,0,6,0,8,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19415⟩, step19416⟩, True.intro⟩, step19417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19418⟩, True.intro⟩, step19419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10196 : Forces 15 137 12 [1,3,0,0,6,0,8,10,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step4638 : Forces 15 137 11 [1,3,0,0,6,0,8,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10191⟩, step10192⟩, True.intro⟩, step10193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10194⟩, step10195⟩, step10196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10197 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19420 : Forces 15 137 13 [1,3,11,0,6,0,8,0,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19421 : Forces 15 137 13 [1,3,11,12,6,0,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19422 : Forces 15 137 13 [1,3,11,0,6,12,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x75d396a1cb4972d0714830a41478e41872083902),(1,p 0xeae5ad44c841c2108),(1,p 0x1d5cb5a84210),(1,p 0x74b5ac4210)] ?_
  decide +kernel

theorem step29764 : Forces 15 137 14 [1,3,11,0,6,0,8,12,9,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29765 : Forces 15 137 14 [1,3,11,13,6,0,8,12,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29766 : Forces 15 137 14 [1,3,11,0,6,13,8,12,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step29767 : Forces 15 137 14 [1,3,11,0,6,0,8,12,9,10,13,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29768 : Forces 15 137 14 [1,3,11,0,6,0,8,12,9,10,0,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19423 : Forces 15 137 13 [1,3,11,0,6,0,8,12,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step29764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29765⟩, True.intro⟩, step29766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29767⟩, step29768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19424 : Forces 15 137 13 [1,3,11,0,6,0,8,0,9,10,12,0,5,2] [] Required := by
  refine priced 9999 [(351,p 0x74e62c731439892e5a0e54931478c41862083102),(175,p 0x74e62c731439892e520e4c831478c41852082902),(351,p 0x74e62c731431892e520e4c831478a41852082902),(176,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19425 : Forces 15 137 13 [1,3,11,0,6,0,8,0,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10198 : Forces 15 137 12 [1,3,11,0,6,0,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step19420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19421⟩, True.intro⟩, step19422⟩, True.intro⟩, step19423⟩, True.intro⟩, True.intro⟩, step19424⟩, step19425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10199 : Forces 15 137 12 [1,3,0,11,6,0,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10200 : Forces 15 137 12 [1,3,0,0,6,11,8,0,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step10201 : Forces 15 137 12 [1,3,0,0,6,0,8,11,9,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step10202 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,10,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step19426 : Forces 15 137 13 [1,3,0,0,6,0,8,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19427 : Forces 15 137 13 [1,3,12,0,6,0,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step19428 : Forces 15 137 13 [1,3,0,12,6,0,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step19429 : Forces 15 137 13 [1,3,0,0,6,12,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step19430 : Forces 15 137 13 [1,3,0,0,6,0,8,12,9,10,0,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19431 : Forces 15 137 13 [1,3,0,0,6,0,8,0,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10203 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step19426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19427⟩, step19428⟩, True.intro⟩, step19429⟩, True.intro⟩, step19430⟩, True.intro⟩, True.intro⟩, step19431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4639 : Forces 15 137 11 [1,3,0,0,6,0,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10198⟩, step10199⟩, True.intro⟩, step10200⟩, True.intro⟩, step10201⟩, True.intro⟩, True.intro⟩, step10202⟩, step10203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10204 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19432 : Forces 15 137 13 [1,3,11,0,6,0,8,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19433 : Forces 15 137 13 [1,3,11,12,6,0,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step29769 : Forces 15 137 14 [1,3,11,0,6,12,8,0,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29770 : Forces 15 137 14 [1,3,11,13,6,12,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step40622 : Forces 15 137 17 [1,3,11,0,6,12,8,13,9,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40623 : Forces 15 137 17 [1,3,11,16,6,12,8,13,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step40624 : Forces 15 137 17 [1,3,11,0,6,12,8,13,9,16,10,0,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step40625 : Forces 15 137 17 [1,3,11,0,6,12,8,13,9,0,10,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step38784 : Forces 15 137 16 [1,3,11,0,6,12,8,13,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step40622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40624⟩, True.intro⟩, step40625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35961 : Forces 15 137 15 [1,3,11,0,6,12,8,13,9,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38784
  decide +kernel

theorem step29771 : Forces 15 137 14 [1,3,11,0,6,12,8,13,9,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step35961
  decide +kernel

theorem step29772 : Forces 15 137 14 [1,3,11,0,6,12,8,0,9,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step29773 : Forces 15 137 14 [1,3,11,0,6,12,8,0,9,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step19434 : Forces 15 137 13 [1,3,11,0,6,12,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29771⟩, True.intro⟩, step29772⟩, True.intro⟩, step29773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29774 : Forces 15 137 14 [1,3,11,0,6,0,8,12,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29775 : Forces 15 137 14 [1,3,11,13,6,0,8,12,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step29776 : Forces 15 137 14 [1,3,11,0,6,13,8,12,9,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29777 : Forces 15 137 14 [1,3,11,0,6,0,8,12,9,13,10,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73144c831478a41852082902),(702,p 0x74e62c73144c831468a41852082902),(175,p 0x73183c63142108),(702,p 0x318c)] ?_
  decide +kernel

theorem step29778 : Forces 15 137 14 [1,3,11,0,6,0,8,12,9,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19435 : Forces 15 137 13 [1,3,11,0,6,0,8,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29775⟩, True.intro⟩, step29776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29777⟩, True.intro⟩, step29778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19436 : Forces 15 137 13 [1,3,11,0,6,0,8,0,9,12,10,0,5,2] [] Required := by
  refine priced 9999 [(351,p 0x74e62c731439892e5a0e54931478c41862083102),(175,p 0x74e62c731439892e520e4c831478c41852082902),(351,p 0x74e62c731431892e520e4c831478a41852082902),(176,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19437 : Forces 15 137 13 [1,3,11,0,6,0,8,0,9,0,10,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10205 : Forces 15 137 12 [1,3,11,0,6,0,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19433⟩, True.intro⟩, step19434⟩, True.intro⟩, step19435⟩, True.intro⟩, step19436⟩, True.intro⟩, step19437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10206 : Forces 15 137 12 [1,3,0,11,6,0,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19438 : Forces 15 137 13 [1,3,0,0,6,11,8,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step29779 : Forces 15 137 14 [1,3,12,0,6,11,8,0,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29780 : Forces 15 137 14 [1,3,12,13,6,11,8,0,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step35962 : Forces 15 137 15 [1,3,12,0,6,11,8,13,9,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35963 : Forces 15 137 15 [1,3,12,14,6,11,8,13,9,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step35964 : Forces 15 137 15 [1,3,12,0,6,11,8,13,9,14,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d398b1cc50c62478a41852082902)] ?_
  decide +kernel

theorem step35965 : Forces 15 137 15 [1,3,12,0,6,11,8,13,9,0,10,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step29781 : Forces 15 137 14 [1,3,12,0,6,11,8,13,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step35962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35964⟩, True.intro⟩, step35965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29782 : Forces 15 137 14 [1,3,12,0,6,11,8,0,9,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step29783 : Forces 15 137 14 [1,3,12,0,6,11,8,0,9,0,10,13,5,2] [] Required := by
  refine priced 9998 [(526,p 0xe9ca497290712830941478c41862083102),(1053,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step19439 : Forces 15 137 13 [1,3,12,0,6,11,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29781⟩, True.intro⟩, step29782⟩, True.intro⟩, step29783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19440 : Forces 15 137 13 [1,3,0,12,6,11,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 15 [(1,p 0x74e62ce9ca4972d071483094144a083c718838c2)] ?_
  decide +kernel

theorem step19441 : Forces 15 137 13 [1,3,0,0,6,11,8,12,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3a62922d4814a38f34518828c2),(143,p 0x1d398b365a922d4814a38f34518828c2),(286,p 0x74e62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19442 : Forces 15 137 13 [1,3,0,0,6,11,8,0,9,12,10,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62c731439892e5a0e29061482913c618830c2),(625,p 0x74e62c731439892e520e250612828f34518828c2)] ?_
  decide +kernel

theorem step19443 : Forces 15 137 13 [1,3,0,0,6,11,8,0,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step10207 : Forces 15 137 12 [1,3,0,0,6,11,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19439⟩, step19440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19441⟩, True.intro⟩, step19442⟩, True.intro⟩, step19443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19444 : Forces 15 137 13 [1,3,0,0,6,0,8,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29784 : Forces 15 137 14 [1,3,12,0,6,0,8,11,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29785 : Forces 15 137 14 [1,3,12,13,6,0,8,11,9,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step29786 : Forces 15 137 14 [1,3,12,0,6,13,8,11,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step29787 : Forces 15 137 14 [1,3,12,0,6,0,8,11,9,13,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29788 : Forces 15 137 14 [1,3,12,0,6,0,8,11,9,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19445 : Forces 15 137 13 [1,3,12,0,6,0,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29785⟩, True.intro⟩, step29786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29787⟩, True.intro⟩, step29788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19446 : Forces 15 137 13 [1,3,0,12,6,0,8,11,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step19447 : Forces 15 137 13 [1,3,0,0,6,12,8,11,9,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step19448 : Forces 15 137 13 [1,3,0,0,6,0,8,11,9,12,10,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x1d398b1cc50e624992628f34618830c2),(454,p 0x1d398b1cc50c624992628f34518828c2),(182,p 0x1d398b1cc50c624990628d2c518828c2),(182,p 0xe9cc58c628890628d2c518828c2),(182,p 0x74c62c78e628b1c318818c2),(182,p 0xe63068c62891c318818c2)] ?_
  decide +kernel

theorem step19449 : Forces 15 137 13 [1,3,0,0,6,0,8,11,9,0,10,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10208 : Forces 15 137 12 [1,3,0,0,6,0,8,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19445⟩, step19446⟩, True.intro⟩, step19447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19448⟩, True.intro⟩, step19449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10209 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,11,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10210 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,0,10,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4640 : Forces 15 137 11 [1,3,0,0,6,0,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10205⟩, step10206⟩, True.intro⟩, step10207⟩, True.intro⟩, step10208⟩, True.intro⟩, step10209⟩, True.intro⟩, step10210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10211 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10212 : Forces 15 137 12 [1,3,11,0,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10213 : Forces 15 137 12 [1,3,0,11,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step10214 : Forces 15 137 12 [1,3,0,0,6,11,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step19450 : Forces 15 137 13 [1,3,0,0,6,0,8,11,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19451 : Forces 15 137 13 [1,3,12,0,6,0,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19452 : Forces 15 137 13 [1,3,0,12,6,0,8,11,9,0,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19453 : Forces 15 137 13 [1,3,0,0,6,12,8,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step19454 : Forces 15 137 13 [1,3,0,0,6,0,8,11,9,12,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19455 : Forces 15 137 13 [1,3,0,0,6,0,8,11,9,0,12,10,5,2] [] Required := by
  refine priced 9997 [(615,p 0x1d314916a40a51c990628f2c518828c2),(154,p 0xc96a48a520990628f2c518828c2),(769,p 0x5ca52478e628b24318818c2)] ?_
  decide +kernel

theorem step10215 : Forces 15 137 12 [1,3,0,0,6,0,8,11,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step19450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19451⟩, step19452⟩, True.intro⟩, step19453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19454⟩, step19455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19456 : Forces 15 137 13 [1,3,0,0,6,0,8,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19457 : Forces 15 137 13 [1,3,12,0,6,0,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19458 : Forces 15 137 13 [1,3,0,12,6,0,8,0,9,11,0,10,5,2] [] Required := by
  refine priced 10000 [(741,p 0x3a72d431692a520e4c831439882c518828c2),(370,p 0x3a62d42d692a520e4c731439882c518828c2),(370,p 0x8420318c)] ?_
  decide +kernel

theorem step19459 : Forces 15 137 13 [1,3,0,0,6,12,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19460 : Forces 15 137 13 [1,3,0,0,6,0,8,12,9,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19461 : Forces 15 137 13 [1,3,0,0,6,0,8,0,9,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10216 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step19456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19457⟩, step19458⟩, True.intro⟩, step19459⟩, True.intro⟩, step19460⟩, True.intro⟩, True.intro⟩, step19461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10217 : Forces 15 137 12 [1,3,0,0,6,0,8,0,9,0,11,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4641 : Forces 15 137 11 [1,3,0,0,6,0,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step10211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10212⟩, step10213⟩, True.intro⟩, step10214⟩, True.intro⟩, step10215⟩, True.intro⟩, step10216⟩, step10217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2252 : Forces 15 137 10 [1,3,0,0,6,0,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4635⟩, step4636⟩, True.intro⟩, step4637⟩, True.intro⟩, step4638⟩, True.intro⟩, step4639⟩, step4640⟩, step4641⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
