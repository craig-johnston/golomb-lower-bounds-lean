import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89650 : Forces 17 181 15 [1,3,0,0,10,0,9,0,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step89651 : Forces 17 181 15 [1,3,14,0,10,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step89652 : Forces 17 181 15 [1,3,0,14,10,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step112118 : Forces 17 181 16 [1,3,0,0,10,14,9,0,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step112119 : Forces 17 181 16 [1,3,15,0,10,14,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step112120 : Forces 17 181 16 [1,3,0,15,10,14,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(351,p 0x2141ac4282d46592d0714830941442083c718838c2),(175,p 0x10a0d61b316a32b948389418420a2c518828c2),(351,p 0x8506b0c98b51954a41c420c2c518828c2),(527,p 0x2d6b264210)] ?_
  decide +kernel

theorem step112121 : Forces 17 181 16 [1,3,0,0,10,14,9,15,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step112122 : Forces 17 181 16 [1,3,0,0,10,14,9,0,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112123 : Forces 17 181 16 [1,3,0,0,10,14,9,0,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step112124 : Forces 17 181 16 [1,3,0,0,10,14,9,0,0,8,0,12,15,6,5,2] [] Required := by
  refine collision 4 7 11 14 33 ?_
  decide +kernel

theorem step89653 : Forces 17 181 15 [1,3,0,0,10,14,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112119⟩, step112120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112121⟩, step112122⟩, True.intro⟩, step112123⟩, True.intro⟩, step112124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112125 : Forces 17 181 16 [1,3,0,0,10,0,9,14,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112126 : Forces 17 181 16 [1,3,15,0,10,0,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step112127 : Forces 17 181 16 [1,3,0,15,10,0,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141761 : Forces 17 181 17 [1,3,0,0,10,15,9,14,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141762 : Forces 17 181 17 [1,3,16,0,10,15,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step141763 : Forces 17 181 17 [1,3,0,16,10,15,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141764 : Forces 17 181 17 [1,3,0,0,10,15,9,14,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141765 : Forces 17 181 17 [1,3,0,0,10,15,9,14,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141766 : Forces 17 181 17 [1,3,0,0,10,15,9,14,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 4 7 11 14 34 ?_
  decide +kernel

theorem step112128 : Forces 17 181 16 [1,3,0,0,10,15,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141762⟩, step141763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141764⟩, True.intro⟩, step141765⟩, True.intro⟩, step141766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112129 : Forces 17 181 16 [1,3,0,0,10,0,9,14,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112130 : Forces 17 181 16 [1,3,0,0,10,0,9,14,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112131 : Forces 17 181 16 [1,3,0,0,10,0,9,14,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89654 : Forces 17 181 15 [1,3,0,0,10,0,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112126⟩, step112127⟩, True.intro⟩, step112128⟩, True.intro⟩, True.intro⟩, step112129⟩, True.intro⟩, step112130⟩, True.intro⟩, step112131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112132 : Forces 17 181 16 [1,3,0,0,10,0,9,0,14,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step112133 : Forces 17 181 16 [1,3,15,0,10,0,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step112134 : Forces 17 181 16 [1,3,0,15,10,0,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(426,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(212,p 0x2141ac3662d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692e520e4c831439882c518828c2),(213,p 0x2141ac3262d431692a520e44731439882c518828c2),(425,p 0xb5ac318c)] ?_
  decide +kernel

theorem step141767 : Forces 17 181 17 [1,3,0,0,10,15,9,0,14,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step164969 : Forces 17 181 18 [1,3,16,0,10,15,9,0,14,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step164970 : Forces 17 181 18 [1,3,16,17,10,15,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step164971 : Forces 17 181 18 [1,3,16,0,10,15,9,17,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x8506b0d98b50c5a478a41852082902),(769,p 0x735a5cb5a82108),(1539,p 0x6b5a5cb5a82108)] ?_
  decide +kernel

theorem step164972 : Forces 17 181 18 [1,3,16,0,10,15,9,0,14,8,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164973 : Forces 17 181 18 [1,3,16,0,10,15,9,0,14,8,0,12,17,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x21356a18b4992d0714830941478c41862083102),(137,p 0x21356a18b4972d0714830841478c41862083102),(409,p 0x1d356a18b497290712830841478c41852082902),(273,p 0xc98b50b5a4a92838841858841842082102),(136,p 0x325ad444841c2108),(454,p 0x16b5884202108)] ?_
  decide +kernel

theorem step141768 : Forces 17 181 17 [1,3,16,0,10,15,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164971⟩, True.intro⟩, True.intro⟩, step164972⟩, True.intro⟩, step164973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141769 : Forces 17 181 17 [1,3,0,16,10,15,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a4a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step141770 : Forces 17 181 17 [1,3,0,0,10,15,9,16,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step141771 : Forces 17 181 17 [1,3,0,0,10,15,9,0,14,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141772 : Forces 17 181 17 [1,3,0,0,10,15,9,0,14,8,0,12,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step112135 : Forces 17 181 16 [1,3,0,0,10,15,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141768⟩, step141769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141770⟩, True.intro⟩, True.intro⟩, step141771⟩, True.intro⟩, step141772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112136 : Forces 17 181 16 [1,3,0,0,10,0,9,15,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step141773 : Forces 17 181 17 [1,3,0,0,10,0,9,0,14,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141774 : Forces 17 181 17 [1,3,16,0,10,0,9,0,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step141775 : Forces 17 181 17 [1,3,0,16,10,0,9,0,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42835835ab2e520e4c831439882c518828c2),(555,p 0x42835835ab2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step141776 : Forces 17 181 17 [1,3,0,0,10,16,9,0,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step164974 : Forces 17 181 18 [1,3,0,0,10,0,9,16,14,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step174863 : Forces 17 181 19 [1,3,17,0,10,0,9,16,14,8,15,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step174864 : Forces 17 181 19 [1,3,17,18,10,0,9,16,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 35 ?_
  decide +kernel

theorem step174865 : Forces 17 181 19 [1,3,17,0,10,18,9,16,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step174866 : Forces 17 181 19 [1,3,17,0,10,0,9,16,14,8,15,12,18,6,5,2] [] Required := by
  refine collision 7 9 11 13 30 ?_
  decide +kernel

theorem step164975 : Forces 17 181 18 [1,3,17,0,10,0,9,16,14,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174864⟩, True.intro⟩, step174865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164976 : Forces 17 181 18 [1,3,0,17,10,0,9,16,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step164977 : Forces 17 181 18 [1,3,0,0,10,17,9,16,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step164978 : Forces 17 181 18 [1,3,0,0,10,0,9,16,14,8,15,12,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141777 : Forces 17 181 17 [1,3,0,0,10,0,9,16,14,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164975⟩, step164976⟩, True.intro⟩, step164977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141778 : Forces 17 181 17 [1,3,0,0,10,0,9,0,14,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112137 : Forces 17 181 16 [1,3,0,0,10,0,9,0,14,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141774⟩, step141775⟩, True.intro⟩, step141776⟩, True.intro⟩, step141777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112138 : Forces 17 181 16 [1,3,0,0,10,0,9,0,14,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89655 : Forces 17 181 15 [1,3,0,0,10,0,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112133⟩, step112134⟩, True.intro⟩, step112135⟩, True.intro⟩, step112136⟩, True.intro⟩, True.intro⟩, step112137⟩, True.intro⟩, step112138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112139 : Forces 17 181 16 [1,3,0,0,10,0,9,0,0,8,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step112140 : Forces 17 181 16 [1,3,15,0,10,0,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step112141 : Forces 17 181 16 [1,3,0,15,10,0,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 9999 [(222,p 0x2141ac20d5906a8db2620e54931441883c718838c2),(667,p 0x10a0d60d6accae520e44831439882c518828c2),(222,p 0x6b5a55121071e318a1c318818c2)] ?_
  decide +kernel

theorem step112142 : Forces 17 181 16 [1,3,0,0,10,15,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 34 ?_
  decide +kernel

theorem step141779 : Forces 17 181 17 [1,3,0,0,10,0,9,15,0,8,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step164979 : Forces 17 181 18 [1,3,16,0,10,0,9,15,0,8,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x426b585ca4a04a4e44731458841842082102),(4,p 0xd6b452523c63142108),(2,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step164980 : Forces 17 181 18 [1,3,16,17,10,0,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5664b4a0524e4483143988)] ?_
  decide +kernel

theorem step164981 : Forces 17 181 18 [1,3,16,0,10,17,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step174867 : Forces 17 181 19 [1,3,16,0,10,0,9,15,17,8,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step174868 : Forces 17 181 19 [1,3,16,18,10,0,9,15,17,8,14,12,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step177965 : Forces 17 181 22 [1,3,16,0,10,18,9,15,17,8,14,12,0,6,5,2] [21] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177966 : Forces 17 181 22 [1,3,16,21,10,18,9,15,17,8,14,12,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 51 ?_
  decide +kernel

theorem step177967 : Forces 17 181 22 [1,3,16,0,10,18,9,15,17,8,14,12,21,6,5,2] [] Required := by
  refine collision 9 12 12 16 34 ?_
  decide +kernel

theorem step177902 : Forces 17 181 21 [1,3,16,0,10,18,9,15,17,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177353 : Forces 17 181 20 [1,3,16,0,10,18,9,15,17,8,14,12,0,6,5,2] [] Required := by
  refine advance 0 3 ?_ step177902
  decide +kernel

theorem step174869 : Forces 17 181 19 [1,3,16,0,10,18,9,15,17,8,14,12,0,6,5,2] [] Required := by
  refine advance 1 3 ?_ step177353
  decide +kernel

theorem step174870 : Forces 17 181 19 [1,3,16,0,10,0,9,15,17,8,14,12,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step164982 : Forces 17 181 18 [1,3,16,0,10,0,9,15,17,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174868⟩, True.intro⟩, step174869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164983 : Forces 17 181 18 [1,3,16,0,10,0,9,15,0,8,14,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e54931478c41862083102),(4,p 0x64b4a05a4e54831478c41862083102),(12,p 0x64b4a0524e4c831478c41852082902),(8,p 0x5ca4a04a4e44731458841842082102),(4,p 0x52523c63142108),(2,p 0x1294863182108)] ?_
  decide +kernel

theorem step141780 : Forces 17 181 17 [1,3,16,0,10,0,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164980⟩, True.intro⟩, step164981⟩, True.intro⟩, True.intro⟩, step164982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141781 : Forces 17 181 17 [1,3,0,16,10,0,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step141782 : Forces 17 181 17 [1,3,0,0,10,16,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step141783 : Forces 17 181 17 [1,3,0,0,10,0,9,15,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141784 : Forces 17 181 17 [1,3,0,0,10,0,9,15,0,8,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step112143 : Forces 17 181 16 [1,3,0,0,10,0,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141780⟩, step141781⟩, True.intro⟩, step141782⟩, True.intro⟩, True.intro⟩, step141783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141785 : Forces 17 181 17 [1,3,0,0,10,0,9,0,15,8,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step141786 : Forces 17 181 17 [1,3,16,0,10,0,9,0,15,8,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step141787 : Forces 17 181 17 [1,3,0,16,10,0,9,0,15,8,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step141788 : Forces 17 181 17 [1,3,0,0,10,16,9,0,15,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164984 : Forces 17 181 18 [1,3,0,0,10,0,9,16,15,8,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step174871 : Forces 17 181 19 [1,3,17,0,10,0,9,16,15,8,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step174872 : Forces 17 181 19 [1,3,17,18,10,0,9,16,15,8,14,12,0,6,5,2] [] Required := by
  refine collision 0 5 8 12 49 ?_
  decide +kernel

theorem step174873 : Forces 17 181 19 [1,3,17,0,10,18,9,16,15,8,14,12,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step174874 : Forces 17 181 19 [1,3,17,0,10,0,9,16,15,8,14,12,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164985 : Forces 17 181 18 [1,3,17,0,10,0,9,16,15,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174872⟩, True.intro⟩, step174873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164986 : Forces 17 181 18 [1,3,0,17,10,0,9,16,15,8,14,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5644831439882c518828c2)] ?_
  decide +kernel

theorem step164987 : Forces 17 181 18 [1,3,0,0,10,17,9,16,15,8,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step164988 : Forces 17 181 18 [1,3,0,0,10,0,9,16,15,8,14,12,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step141789 : Forces 17 181 17 [1,3,0,0,10,0,9,16,15,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164985⟩, step164986⟩, True.intro⟩, step164987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141790 : Forces 17 181 17 [1,3,0,0,10,0,9,0,15,8,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step112144 : Forces 17 181 16 [1,3,0,0,10,0,9,0,15,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141786⟩, step141787⟩, True.intro⟩, step141788⟩, True.intro⟩, step141789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112145 : Forces 17 181 16 [1,3,0,0,10,0,9,0,0,8,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89656 : Forces 17 181 15 [1,3,0,0,10,0,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112140⟩, step112141⟩, True.intro⟩, step112142⟩, True.intro⟩, step112143⟩, step112144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89657 : Forces 17 181 15 [1,3,0,0,10,0,9,0,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71585 : Forces 17 181 14 [1,3,0,0,10,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89651⟩, step89652⟩, True.intro⟩, step89653⟩, True.intro⟩, step89654⟩, step89655⟩, True.intro⟩, step89656⟩, True.intro⟩, step89657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53295 : Forces 17 181 13 [1,3,0,0,10,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71585
  decide +kernel

theorem step53296 : Forces 17 181 13 [1,3,0,0,10,0,9,0,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 50 [(4,p 0x42e9ab5195ca41c990628f34518828c2),(2,p 0x32c96b5154c841c78c628b1c318818c2),(1,p 0x32b96b51544841c78c62891c318818c2),(1,p 0x195cb5a8aa2420e18c61218c6)] ?_
  decide +kernel

end Pure17L181
