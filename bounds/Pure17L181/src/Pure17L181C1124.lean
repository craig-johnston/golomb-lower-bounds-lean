import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90858 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step90859 : Forces 17 181 15 [1,3,14,0,12,0,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step90860 : Forces 17 181 15 [1,3,0,14,12,0,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x42835874d5a8cae520e4c8314398834518828c2),(1,p 0x5ad64c8420318c1c318818c2),(2,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step114701 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step114702 : Forces 17 181 16 [1,3,15,0,12,14,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step114703 : Forces 17 181 16 [1,3,0,15,12,14,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a32a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step145541 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145542 : Forces 17 181 17 [1,3,16,0,12,14,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b109ab5192d2814938949878a41852082902),(2,p 0x8506b0e98b519292814938949868a41852082902),(5,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145543 : Forces 17 181 17 [1,3,0,16,12,14,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step145544 : Forces 17 181 17 [1,3,0,0,12,14,9,15,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step145545 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145546 : Forces 17 181 17 [1,3,0,0,12,14,9,15,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 35 ?_
  decide +kernel

theorem step114704 : Forces 17 181 16 [1,3,0,0,12,14,9,15,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145542⟩, step145543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145544⟩, True.intro⟩, step145545⟩, True.intro⟩, step145546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145547 : Forces 17 181 17 [1,3,0,0,12,14,9,0,15,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145548 : Forces 17 181 17 [1,3,16,0,12,14,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621356a18b497290712830841478a41852082902),(2,p 0x10a0d61d316a18b495290712830841468a41852082902),(5,p 0x16b5884202108)] ?_
  decide +kernel

theorem step145549 : Forces 17 181 17 [1,3,0,16,12,14,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 4999 [(345,p 0x8506b0e98b50c5a4b948389418420a2c518828c2),(172,p 0x4283586cc5a862d254a41c420c2c518828c2),(345,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step145550 : Forces 17 181 17 [1,3,0,0,12,14,9,16,15,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145551 : Forces 17 181 17 [1,3,0,0,12,14,9,0,15,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step145552 : Forces 17 181 17 [1,3,0,0,12,14,9,0,15,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 35 ?_
  decide +kernel

theorem step114705 : Forces 17 181 16 [1,3,0,0,12,14,9,0,15,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145548⟩, step145549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145550⟩, True.intro⟩, True.intro⟩, step145551⟩, True.intro⟩, step145552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114706 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step114707 : Forces 17 181 16 [1,3,0,0,12,14,9,0,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90861 : Forces 17 181 15 [1,3,0,0,12,14,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114702⟩, step114703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114704⟩, step114705⟩, True.intro⟩, step114706⟩, True.intro⟩, step114707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114708 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step114709 : Forces 17 181 16 [1,3,15,0,12,0,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step114710 : Forces 17 181 16 [1,3,0,15,12,0,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step145553 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145554 : Forces 17 181 17 [1,3,16,0,12,15,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b109ab5192d2814938949878a41852082902),(2,p 0x8506b0e98b519292814938949868a41852082902),(5,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145555 : Forces 17 181 17 [1,3,0,16,12,15,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step145556 : Forces 17 181 17 [1,3,0,0,12,15,9,14,16,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3a62d4316916b40f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step145557 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145558 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114711 : Forces 17 181 16 [1,3,0,0,12,15,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145554⟩, step145555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145556⟩, True.intro⟩, step145557⟩, True.intro⟩, step145558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114712 : Forces 17 181 16 [1,3,0,0,12,0,9,14,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a0990628f2c518828c2),(1,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step114713 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114714 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step90862 : Forces 17 181 15 [1,3,0,0,12,0,9,14,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114709⟩, step114710⟩, True.intro⟩, step114711⟩, True.intro⟩, True.intro⟩, step114712⟩, True.intro⟩, step114713⟩, True.intro⟩, step114714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114715 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step114716 : Forces 17 181 16 [1,3,15,0,12,0,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step114717 : Forces 17 181 16 [1,3,0,15,12,0,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step114718 : Forces 17 181 16 [1,3,0,0,12,15,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114719 : Forces 17 181 16 [1,3,0,0,12,0,9,15,14,10,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114720 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,10,15,8,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0d6106ac6b545ca41c990628f2c518828c2),(385,p 0x21080c63091c318818c2),(1923,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step114721 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,10,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step90863 : Forces 17 181 15 [1,3,0,0,12,0,9,0,14,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114716⟩, step114717⟩, True.intro⟩, step114718⟩, True.intro⟩, step114719⟩, True.intro⟩, True.intro⟩, step114720⟩, True.intro⟩, step114721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90864 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,10,14,8,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x42835841ab20d51b64c41ca9262913c718838c2),(334,p 0x42835841ab1ad5195cb41c990628f2c518828c2),(500,p 0x1321080c63091c318818c2),(500,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step90865 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,10,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71736 : Forces 17 181 14 [1,3,0,0,12,0,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90859⟩, step90860⟩, True.intro⟩, step90861⟩, True.intro⟩, step90862⟩, step90863⟩, True.intro⟩, step90864⟩, True.intro⟩, step90865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53804 : Forces 17 181 13 [1,3,0,0,12,0,9,0,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71736
  decide +kernel

end Pure17L181
