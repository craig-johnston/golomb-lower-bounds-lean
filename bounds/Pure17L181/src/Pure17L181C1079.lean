import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90074 : Forces 17 181 15 [1,3,0,0,0,10,0,0,12,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step90075 : Forces 17 181 15 [1,3,14,0,0,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step113063 : Forces 17 181 16 [1,3,0,14,0,10,0,0,12,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step113064 : Forces 17 181 16 [1,3,15,14,0,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c294a)] ?_
  decide +kernel

theorem step113065 : Forces 17 181 16 [1,3,0,14,15,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x2141ac4272d4316932a94730839439c834618830c2),(667,p 0x10a0d619316a18b4954c839839ca2c418820c2),(1333,p 0x5ad644739c18c6),(667,p 0x2239ce)] ?_
  decide +kernel

theorem step143159 : Forces 17 181 17 [1,3,0,14,0,10,15,0,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step143160 : Forces 17 181 17 [1,3,16,14,0,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166044 : Forces 17 181 18 [1,3,0,14,16,10,15,0,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166045 : Forces 17 181 18 [1,3,17,14,16,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step175393 : Forces 17 181 19 [1,3,0,14,16,10,15,17,12,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175394 : Forces 17 181 19 [1,3,18,14,16,10,15,17,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 52 ?_
  decide +kernel

theorem step175395 : Forces 17 181 19 [1,3,0,14,16,10,15,17,12,8,18,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step175396 : Forces 17 181 19 [1,3,0,14,16,10,15,17,12,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166046 : Forces 17 181 18 [1,3,0,14,16,10,15,17,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175395⟩, True.intro⟩, step175396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166047 : Forces 17 181 18 [1,3,0,14,16,10,15,0,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166048 : Forces 17 181 18 [1,3,0,14,16,10,15,0,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143161 : Forces 17 181 17 [1,3,0,14,16,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166046⟩, True.intro⟩, True.intro⟩, step166047⟩, True.intro⟩, step166048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143162 : Forces 17 181 17 [1,3,0,14,0,10,15,16,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431691e314824418820c2),(2,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step143163 : Forces 17 181 17 [1,3,0,14,0,10,15,0,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143164 : Forces 17 181 17 [1,3,0,14,0,10,15,0,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step113066 : Forces 17 181 16 [1,3,0,14,0,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143160⟩, True.intro⟩, step143161⟩, True.intro⟩, True.intro⟩, step143162⟩, True.intro⟩, True.intro⟩, step143163⟩, True.intro⟩, step143164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113067 : Forces 17 181 16 [1,3,0,14,0,10,0,15,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(217,p 0x2141ac4272d4316918b41528e622394834618830c2),(435,p 0x10a0d619316a18b49320e61e31482c418820c2),(435,p 0x10a0d619316a18b49320e61e314824418820c2),(1739,p 0x2d6b0e738529418c6),(652,p 0x739c294a)] ?_
  decide +kernel

theorem step113068 : Forces 17 181 16 [1,3,0,14,0,10,0,0,12,8,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735465528e622394834618830c2),(476,p 0x44739c294a1c318818c2),(953,p 0x2239ce)] ?_
  decide +kernel

theorem step113069 : Forces 17 181 16 [1,3,0,14,0,10,0,0,12,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step90076 : Forces 17 181 15 [1,3,0,14,0,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113064⟩, True.intro⟩, step113065⟩, True.intro⟩, step113066⟩, step113067⟩, True.intro⟩, True.intro⟩, step113068⟩, True.intro⟩, step113069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113070 : Forces 17 181 16 [1,3,0,0,14,10,0,0,12,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step113071 : Forces 17 181 16 [1,3,15,0,14,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step143165 : Forces 17 181 17 [1,3,0,15,14,10,0,0,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step143166 : Forces 17 181 17 [1,3,16,15,14,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166049 : Forces 17 181 18 [1,3,0,15,14,10,16,0,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166050 : Forces 17 181 18 [1,3,17,15,14,10,16,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166051 : Forces 17 181 18 [1,3,0,15,14,10,16,17,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step166052 : Forces 17 181 18 [1,3,0,15,14,10,16,0,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166053 : Forces 17 181 18 [1,3,0,15,14,10,16,0,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 39 ?_
  decide +kernel

theorem step143167 : Forces 17 181 17 [1,3,0,15,14,10,16,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166051⟩, True.intro⟩, True.intro⟩, step166052⟩, True.intro⟩, step166053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143168 : Forces 17 181 17 [1,3,0,15,14,10,0,16,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(278,p 0x10a0d621396a18b48c5a0a94730839439c834618830c2),(555,p 0x10a0d61d356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step143169 : Forces 17 181 17 [1,3,0,15,14,10,0,0,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step143170 : Forces 17 181 17 [1,3,0,15,14,10,0,0,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113072 : Forces 17 181 16 [1,3,0,15,14,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143167⟩, step143168⟩, True.intro⟩, True.intro⟩, step143169⟩, True.intro⟩, step143170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143171 : Forces 17 181 17 [1,3,0,0,14,10,15,0,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step143172 : Forces 17 181 17 [1,3,16,0,14,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166054 : Forces 17 181 18 [1,3,0,16,14,10,15,0,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166055 : Forces 17 181 18 [1,3,17,16,14,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step175397 : Forces 17 181 19 [1,3,0,16,14,10,15,17,12,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175398 : Forces 17 181 19 [1,3,18,16,14,10,15,17,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 37 ?_
  decide +kernel

theorem step175399 : Forces 17 181 19 [1,3,0,16,14,10,15,17,12,8,18,9,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 55 ?_
  decide +kernel

theorem step175400 : Forces 17 181 19 [1,3,0,16,14,10,15,17,12,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166056 : Forces 17 181 18 [1,3,0,16,14,10,15,17,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175399⟩, True.intro⟩, step175400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166057 : Forces 17 181 18 [1,3,0,16,14,10,15,0,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166058 : Forces 17 181 18 [1,3,0,16,14,10,15,0,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143173 : Forces 17 181 17 [1,3,0,16,14,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166056⟩, True.intro⟩, True.intro⟩, step166057⟩, True.intro⟩, step166058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166059 : Forces 17 181 18 [1,3,0,0,14,10,15,16,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step166060 : Forces 17 181 18 [1,3,17,0,14,10,15,16,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166061 : Forces 17 181 18 [1,3,0,17,14,10,15,16,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step166062 : Forces 17 181 18 [1,3,0,0,14,10,15,16,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166063 : Forces 17 181 18 [1,3,0,0,14,10,15,16,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step143174 : Forces 17 181 17 [1,3,0,0,14,10,15,16,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166060⟩, step166061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166062⟩, True.intro⟩, step166063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143175 : Forces 17 181 17 [1,3,0,0,14,10,15,0,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143176 : Forces 17 181 17 [1,3,0,0,14,10,15,0,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step113073 : Forces 17 181 16 [1,3,0,0,14,10,15,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143172⟩, step143173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143174⟩, True.intro⟩, True.intro⟩, step143175⟩, True.intro⟩, step143176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143177 : Forces 17 181 17 [1,3,0,0,14,10,0,15,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step143178 : Forces 17 181 17 [1,3,16,0,14,10,0,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166064 : Forces 17 181 18 [1,3,0,16,14,10,0,15,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step166065 : Forces 17 181 18 [1,3,17,16,14,10,0,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166066 : Forces 17 181 18 [1,3,0,16,14,10,17,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step166067 : Forces 17 181 18 [1,3,0,16,14,10,0,15,12,8,17,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8b94730939439c834618830c2),(715,p 0x739c18c6)] ?_
  decide +kernel

theorem step166068 : Forces 17 181 18 [1,3,0,16,14,10,0,15,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143179 : Forces 17 181 17 [1,3,0,16,14,10,0,15,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166067⟩, True.intro⟩, step166068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166069 : Forces 17 181 18 [1,3,0,0,14,10,16,15,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step166070 : Forces 17 181 18 [1,3,17,0,14,10,16,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166071 : Forces 17 181 18 [1,3,0,17,14,10,16,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step166072 : Forces 17 181 18 [1,3,0,0,14,10,16,15,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166073 : Forces 17 181 18 [1,3,0,0,14,10,16,15,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step143180 : Forces 17 181 17 [1,3,0,0,14,10,16,15,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166070⟩, step166071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166072⟩, True.intro⟩, step166073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143181 : Forces 17 181 17 [1,3,0,0,14,10,0,15,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step143182 : Forces 17 181 17 [1,3,0,0,14,10,0,15,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113074 : Forces 17 181 16 [1,3,0,0,14,10,0,15,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143178⟩, step143179⟩, True.intro⟩, True.intro⟩, step143180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143181⟩, True.intro⟩, step143182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113075 : Forces 17 181 16 [1,3,0,0,14,10,0,0,12,8,15,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step113076 : Forces 17 181 16 [1,3,0,0,14,10,0,0,12,8,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step90077 : Forces 17 181 15 [1,3,0,0,14,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113071⟩, step113072⟩, True.intro⟩, True.intro⟩, step113073⟩, step113074⟩, True.intro⟩, True.intro⟩, step113075⟩, True.intro⟩, step113076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113077 : Forces 17 181 16 [1,3,0,0,0,10,14,0,12,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step113078 : Forces 17 181 16 [1,3,15,0,0,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step143183 : Forces 17 181 17 [1,3,0,15,0,10,14,0,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step143184 : Forces 17 181 17 [1,3,16,15,0,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166074 : Forces 17 181 18 [1,3,0,15,16,10,14,0,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166075 : Forces 17 181 18 [1,3,17,15,16,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166076 : Forces 17 181 18 [1,3,0,15,16,10,14,17,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step166077 : Forces 17 181 18 [1,3,0,15,16,10,14,0,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166078 : Forces 17 181 18 [1,3,0,15,16,10,14,0,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step143185 : Forces 17 181 17 [1,3,0,15,16,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166076⟩, True.intro⟩, True.intro⟩, step166077⟩, True.intro⟩, step166078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143186 : Forces 17 181 17 [1,3,0,15,0,10,14,16,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431691e314824418820c2),(2,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step143187 : Forces 17 181 17 [1,3,0,15,0,10,14,0,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143188 : Forces 17 181 17 [1,3,0,15,0,10,14,0,12,8,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step113079 : Forces 17 181 16 [1,3,0,15,0,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143184⟩, True.intro⟩, step143185⟩, True.intro⟩, True.intro⟩, step143186⟩, True.intro⟩, True.intro⟩, step143187⟩, True.intro⟩, step143188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143189 : Forces 17 181 17 [1,3,0,0,15,10,14,0,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step143190 : Forces 17 181 17 [1,3,16,0,15,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166079 : Forces 17 181 18 [1,3,0,16,15,10,14,0,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step166080 : Forces 17 181 18 [1,3,17,16,15,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166081 : Forces 17 181 18 [1,3,0,16,15,10,14,17,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step166082 : Forces 17 181 18 [1,3,0,16,15,10,14,0,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step166083 : Forces 17 181 18 [1,3,0,16,15,10,14,0,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 39 ?_
  decide +kernel

theorem step143191 : Forces 17 181 17 [1,3,0,16,15,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166081⟩, True.intro⟩, True.intro⟩, step166082⟩, True.intro⟩, step166083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166084 : Forces 17 181 18 [1,3,0,0,15,10,14,16,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step166085 : Forces 17 181 18 [1,3,17,0,15,10,14,16,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166086 : Forces 17 181 18 [1,3,0,17,15,10,14,16,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step166087 : Forces 17 181 18 [1,3,0,0,15,10,14,16,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step166088 : Forces 17 181 18 [1,3,0,0,15,10,14,16,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step143192 : Forces 17 181 17 [1,3,0,0,15,10,14,16,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166085⟩, step166086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166087⟩, True.intro⟩, step166088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143193 : Forces 17 181 17 [1,3,0,0,15,10,14,0,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step143194 : Forces 17 181 17 [1,3,0,0,15,10,14,0,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step113080 : Forces 17 181 16 [1,3,0,0,15,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143190⟩, step143191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143192⟩, True.intro⟩, True.intro⟩, step143193⟩, True.intro⟩, step143194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143195 : Forces 17 181 17 [1,3,0,0,0,10,14,15,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step143196 : Forces 17 181 17 [1,3,16,0,0,10,14,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step143197 : Forces 17 181 17 [1,3,0,16,0,10,14,15,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431691e314824418820c2),(2,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step166089 : Forces 17 181 18 [1,3,0,0,16,10,14,15,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step166090 : Forces 17 181 18 [1,3,17,0,16,10,14,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step175401 : Forces 17 181 19 [1,3,0,17,16,10,14,15,12,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175402 : Forces 17 181 19 [1,3,18,17,16,10,14,15,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 10 35 ?_
  decide +kernel

theorem step175403 : Forces 17 181 19 [1,3,0,17,16,10,14,15,12,8,18,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step175404 : Forces 17 181 19 [1,3,0,17,16,10,14,15,12,8,0,9,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step166091 : Forces 17 181 18 [1,3,0,17,16,10,14,15,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175403⟩, True.intro⟩, step175404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166092 : Forces 17 181 18 [1,3,0,0,16,10,14,15,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166093 : Forces 17 181 18 [1,3,0,0,16,10,14,15,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 16 39 ?_
  decide +kernel

theorem step143198 : Forces 17 181 17 [1,3,0,0,16,10,14,15,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166090⟩, step166091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166092⟩, True.intro⟩, step166093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143199 : Forces 17 181 17 [1,3,0,0,0,10,14,15,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143200 : Forces 17 181 17 [1,3,0,0,0,10,14,15,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step113081 : Forces 17 181 16 [1,3,0,0,0,10,14,15,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143196⟩, step143197⟩, step143198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143199⟩, True.intro⟩, step143200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113082 : Forces 17 181 16 [1,3,0,0,0,10,14,0,12,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step113083 : Forces 17 181 16 [1,3,0,0,0,10,14,0,12,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step90078 : Forces 17 181 15 [1,3,0,0,0,10,14,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113078⟩, step113079⟩, step113080⟩, True.intro⟩, True.intro⟩, step113081⟩, True.intro⟩, True.intro⟩, step113082⟩, True.intro⟩, step113083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113084 : Forces 17 181 16 [1,3,0,0,0,10,0,14,12,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step113085 : Forces 17 181 16 [1,3,15,0,0,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step143201 : Forces 17 181 17 [1,3,0,15,0,10,0,14,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step143202 : Forces 17 181 17 [1,3,16,15,0,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step143203 : Forces 17 181 17 [1,3,0,15,16,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step143204 : Forces 17 181 17 [1,3,0,15,0,10,16,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step143205 : Forces 17 181 17 [1,3,0,15,0,10,0,14,12,8,16,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51728e622394834618830c2),(715,p 0xe738529418c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step143206 : Forces 17 181 17 [1,3,0,15,0,10,0,14,12,8,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e626394834618830c2),(4,p 0x426ad4316916b41728e622394834618830c2),(12,p 0x3a6ad4316916b41524e622394834518828c2),(8,p 0x19316a16b49320e61e294824418820c2),(4,p 0x325ad4447398314a1c318818c2),(2,p 0x16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step113086 : Forces 17 181 16 [1,3,0,15,0,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143202⟩, True.intro⟩, step143203⟩, True.intro⟩, step143204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143205⟩, True.intro⟩, step143206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143207 : Forces 17 181 17 [1,3,0,0,15,10,0,14,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step143208 : Forces 17 181 17 [1,3,16,0,15,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step166094 : Forces 17 181 18 [1,3,0,16,15,10,0,14,12,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step166095 : Forces 17 181 18 [1,3,17,16,15,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step166096 : Forces 17 181 18 [1,3,0,16,15,10,17,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step166097 : Forces 17 181 18 [1,3,0,16,15,10,0,14,12,8,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step166098 : Forces 17 181 18 [1,3,0,16,15,10,0,14,12,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step143209 : Forces 17 181 17 [1,3,0,16,15,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166097⟩, True.intro⟩, step166098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143210 : Forces 17 181 17 [1,3,0,0,15,10,16,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step143211 : Forces 17 181 17 [1,3,0,0,15,10,0,14,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step143212 : Forces 17 181 17 [1,3,0,0,15,10,0,14,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step113087 : Forces 17 181 16 [1,3,0,0,15,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143208⟩, step143209⟩, True.intro⟩, True.intro⟩, step143210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143211⟩, True.intro⟩, step143212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143213 : Forces 17 181 17 [1,3,0,0,0,10,15,14,12,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step143214 : Forces 17 181 17 [1,3,16,0,0,10,15,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step143215 : Forces 17 181 17 [1,3,0,16,0,10,15,14,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431691e314824418820c2),(2,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step143216 : Forces 17 181 17 [1,3,0,0,16,10,15,14,12,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step143217 : Forces 17 181 17 [1,3,0,0,0,10,15,14,12,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143218 : Forces 17 181 17 [1,3,0,0,0,10,15,14,12,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step113088 : Forces 17 181 16 [1,3,0,0,0,10,15,14,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143214⟩, step143215⟩, step143216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143217⟩, True.intro⟩, step143218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113089 : Forces 17 181 16 [1,3,0,0,0,10,0,14,12,8,15,9,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x8506b083563daa2e51cc44f34618830c2),(323,p 0x35ad2239cc3491c318818c2),(967,p 0x739c59218c6),(323,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step113090 : Forces 17 181 16 [1,3,0,0,0,10,0,14,12,8,0,9,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90079 : Forces 17 181 15 [1,3,0,0,0,10,0,14,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113085⟩, step113086⟩, step113087⟩, True.intro⟩, step113088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113089⟩, True.intro⟩, step113090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90080 : Forces 17 181 15 [1,3,0,0,0,10,0,0,12,8,14,9,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step90081 : Forces 17 181 15 [1,3,0,0,0,10,0,0,12,8,0,9,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71638 : Forces 17 181 14 [1,3,0,0,0,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90075⟩, step90076⟩, step90077⟩, True.intro⟩, step90078⟩, step90079⟩, True.intro⟩, True.intro⟩, step90080⟩, True.intro⟩, step90081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53465 : Forces 17 181 13 [1,3,0,0,0,10,0,0,12,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71638
  decide +kernel

theorem step53466 : Forces 17 181 13 [1,3,0,0,0,10,0,0,0,8,12,9,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa32cae51cc45134618830c2),(666,p 0x2a89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step53467 : Forces 17 181 13 [1,3,0,0,0,10,0,0,0,8,0,9,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53468 : Forces 17 181 13 [1,3,0,0,0,0,10,0,0,8,0,9,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c9683954cf34618830c2),(4,p 0x10a0d621356a32b96839544f34618830c2),(12,p 0x10a0d61d356a32b94839344f34518828c2),(8,p 0x109ad619316a2ea9283913cb24418820c2),(4,p 0x1ad6992d6a2a890838f3491c318818c2),(2,p 0x1ad68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step53469 : Forces 17 181 13 [1,3,12,0,0,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step90082 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step90083 : Forces 17 181 15 [1,3,14,12,0,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step90084 : Forces 17 181 15 [1,3,0,12,14,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step113091 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113092 : Forces 17 181 16 [1,3,15,12,0,14,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step113093 : Forces 17 181 16 [1,3,0,12,15,14,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x2141ac4282d46d92d0714830941442083c718838c2),(492,p 0x10a0d61b316a32a948389418420a2c518828c2),(655,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step143219 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143220 : Forces 17 181 17 [1,3,16,12,0,14,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step143221 : Forces 17 181 17 [1,3,0,12,16,14,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e2c518828c2),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step143222 : Forces 17 181 17 [1,3,0,12,0,14,10,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143223 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step143224 : Forces 17 181 17 [1,3,0,12,0,14,10,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step113094 : Forces 17 181 16 [1,3,0,12,0,14,10,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143220⟩, True.intro⟩, step143221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143222⟩, True.intro⟩, step143223⟩, True.intro⟩, step143224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143225 : Forces 17 181 17 [1,3,0,12,0,14,10,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step143226 : Forces 17 181 17 [1,3,16,12,0,14,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step143227 : Forces 17 181 17 [1,3,0,12,16,14,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d254a41c420c2c518828c2)] ?_
  decide +kernel

theorem step166099 : Forces 17 181 18 [1,3,0,12,0,14,10,16,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step166100 : Forces 17 181 18 [1,3,17,12,0,14,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x213dac3262d42d691e3148),(2857,p 0xb5ac294a)] ?_
  decide +kernel

theorem step166101 : Forces 17 181 18 [1,3,0,12,17,14,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step166102 : Forces 17 181 18 [1,3,0,12,0,14,10,16,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step166103 : Forces 17 181 18 [1,3,0,12,0,14,10,16,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143228 : Forces 17 181 17 [1,3,0,12,0,14,10,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166100⟩, True.intro⟩, step166101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166102⟩, True.intro⟩, step166103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143229 : Forces 17 181 17 [1,3,0,12,0,14,10,0,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143230 : Forces 17 181 17 [1,3,0,12,0,14,10,0,15,8,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step113095 : Forces 17 181 16 [1,3,0,12,0,14,10,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143226⟩, True.intro⟩, step143227⟩, True.intro⟩, True.intro⟩, step143228⟩, True.intro⟩, True.intro⟩, step143229⟩, True.intro⟩, step143230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113096 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step113097 : Forces 17 181 16 [1,3,0,12,0,14,10,0,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step90085 : Forces 17 181 15 [1,3,0,12,0,14,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113092⟩, True.intro⟩, step113093⟩, True.intro⟩, True.intro⟩, step113094⟩, step113095⟩, True.intro⟩, step113096⟩, True.intro⟩, step113097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113098 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step113099 : Forces 17 181 16 [1,3,15,12,0,0,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step113100 : Forces 17 181 16 [1,3,0,12,15,0,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(555,p 0x2141ac3662d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step143231 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143232 : Forces 17 181 17 [1,3,16,12,0,15,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step143233 : Forces 17 181 17 [1,3,0,12,16,15,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e2c518828c2),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step143234 : Forces 17 181 17 [1,3,0,12,0,15,10,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step143235 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143236 : Forces 17 181 17 [1,3,0,12,0,15,10,14,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step113101 : Forces 17 181 16 [1,3,0,12,0,15,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143232⟩, True.intro⟩, step143233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143234⟩, True.intro⟩, step143235⟩, True.intro⟩, step143236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113102 : Forces 17 181 16 [1,3,0,12,0,0,10,14,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(580,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(145,p 0x10a0d61b316a18b48b5a089e31482c518828c2),(289,p 0x10a0d619316a18b48b5a089e31482c518828c2),(145,p 0x8506b0c98b50c5a489e314824418820c2),(1305,p 0xb5ac318c)] ?_
  decide +kernel

theorem step113103 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step113104 : Forces 17 181 16 [1,3,0,12,0,0,10,14,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step90086 : Forces 17 181 15 [1,3,0,12,0,0,10,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113099⟩, True.intro⟩, step113100⟩, step113101⟩, True.intro⟩, True.intro⟩, step113102⟩, True.intro⟩, step113103⟩, True.intro⟩, step113104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90087 : Forces 17 181 15 [1,3,0,12,0,0,10,0,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(247,p 0x4283586cc5a862d25ca41c9a239482c518828c2),(123,p 0x4283586cc5a862d254a41c89e39482c518828c2),(741,p 0x4283586cc5a862d254a41c89e31482c418820c2),(1482,p 0xb5ac421034529418c6),(493,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step90088 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,8,14,9,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d51964b41caa2394834618830c2),(1,p 0x1ad69321081a294a1c318818c2),(6,p 0x26421034529418c6)] ?_
  decide +kernel

theorem step90089 : Forces 17 181 15 [1,3,0,12,0,0,10,0,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step71639 : Forces 17 181 14 [1,3,0,12,0,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90083⟩, True.intro⟩, step90084⟩, step90085⟩, True.intro⟩, step90086⟩, step90087⟩, True.intro⟩, step90088⟩, True.intro⟩, step90089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53470 : Forces 17 181 13 [1,3,0,12,0,0,10,0,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71639
  decide +kernel

end Pure17L181
