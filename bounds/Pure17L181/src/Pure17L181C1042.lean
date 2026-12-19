import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53267 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,8,12,0,0,6,5,2] [] Required := by
  refine priced 9998 [(143,p 0x861418b20c50e624cae59cc5513c618830c2),(190,p 0x861418b20c50d624cae59cc4cf34618830c2),(429,p 0x42d98c58c628aa641cc3cd24418820c2),(333,p 0x42d98c58c628aa239cc3cd24418820c2),(95,p 0x1d64c62c99e39cc34b1c318818c2),(191,p 0x6cc63089e39cc3491c318818c2),(429,p 0x631844739c59218c6)] ?_
  decide +kernel

theorem step89562 : Forces 17 181 15 [1,3,0,0,0,9,0,0,10,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89563 : Forces 17 181 15 [1,3,14,0,0,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step111838 : Forces 17 181 16 [1,3,0,14,0,9,0,0,10,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step111839 : Forces 17 181 16 [1,3,15,14,0,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step141281 : Forces 17 181 17 [1,3,0,14,15,9,0,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step141282 : Forces 17 181 17 [1,3,16,14,15,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step164439 : Forces 17 181 18 [1,3,0,14,15,9,16,0,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164440 : Forces 17 181 18 [1,3,17,14,15,9,16,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step164441 : Forces 17 181 18 [1,3,0,14,15,9,16,17,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42735864c5a85ad224418820c2),(1666,p 0x5ad6)] ?_
  decide +kernel

theorem step164442 : Forces 17 181 18 [1,3,0,14,15,9,16,0,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step164443 : Forces 17 181 18 [1,3,0,14,15,9,16,0,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 40 ?_
  decide +kernel

theorem step141283 : Forces 17 181 17 [1,3,0,14,15,9,16,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164441⟩, True.intro⟩, True.intro⟩, step164442⟩, True.intro⟩, step164443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164444 : Forces 17 181 18 [1,3,0,14,15,9,0,16,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164445 : Forces 17 181 18 [1,3,17,14,15,9,0,16,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step164446 : Forces 17 181 18 [1,3,0,14,15,9,17,16,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step164447 : Forces 17 181 18 [1,3,0,14,15,9,0,16,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step164448 : Forces 17 181 18 [1,3,0,14,15,9,0,16,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 29 ?_
  decide +kernel

theorem step141284 : Forces 17 181 17 [1,3,0,14,15,9,0,16,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164447⟩, True.intro⟩, step164448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141285 : Forces 17 181 17 [1,3,0,14,15,9,0,0,10,8,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141286 : Forces 17 181 17 [1,3,0,14,15,9,0,0,10,8,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111840 : Forces 17 181 16 [1,3,0,14,15,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141283⟩, step141284⟩, True.intro⟩, True.intro⟩, step141285⟩, True.intro⟩, step141286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141287 : Forces 17 181 17 [1,3,0,14,0,9,15,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step141288 : Forces 17 181 17 [1,3,16,14,0,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step164449 : Forces 17 181 18 [1,3,0,14,16,9,15,0,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164450 : Forces 17 181 18 [1,3,17,14,16,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step164451 : Forces 17 181 18 [1,3,0,14,16,9,15,17,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42735864c5a85ad224418820c2),(1666,p 0x5ad6)] ?_
  decide +kernel

theorem step164452 : Forces 17 181 18 [1,3,0,14,16,9,15,0,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164453 : Forces 17 181 18 [1,3,0,14,16,9,15,0,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141289 : Forces 17 181 17 [1,3,0,14,16,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164451⟩, True.intro⟩, True.intro⟩, step164452⟩, True.intro⟩, step164453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141290 : Forces 17 181 17 [1,3,0,14,0,9,15,16,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431691e31482c418820c2),(1,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step141291 : Forces 17 181 17 [1,3,0,14,0,9,15,0,10,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141292 : Forces 17 181 17 [1,3,0,14,0,9,15,0,10,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step111841 : Forces 17 181 16 [1,3,0,14,0,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141288⟩, True.intro⟩, step141289⟩, True.intro⟩, True.intro⟩, step141290⟩, True.intro⟩, True.intro⟩, step141291⟩, True.intro⟩, step141292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111842 : Forces 17 181 16 [1,3,0,14,0,9,0,15,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(238,p 0x2141ac4272d4356918b41728e626394834618830c2),(238,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(714,p 0x109cd619316a16b49320e61e314824418820c2),(715,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step111843 : Forces 17 181 16 [1,3,0,14,0,9,0,0,10,8,15,12,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x2141ac20d58e6a86b5265728e626394834618830c2),(196,p 0x2141ac20d58e6a86b5265528e622394834618830c2),(588,p 0x427b5855320e61e314824418820c2),(1373,p 0x88e738529418c6),(392,p 0xe738529418c6)] ?_
  decide +kernel

theorem step111844 : Forces 17 181 16 [1,3,0,14,0,9,0,0,10,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step89564 : Forces 17 181 15 [1,3,0,14,0,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111839⟩, True.intro⟩, step111840⟩, True.intro⟩, step111841⟩, step111842⟩, True.intro⟩, True.intro⟩, step111843⟩, True.intro⟩, step111844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111845 : Forces 17 181 16 [1,3,0,0,14,9,0,0,10,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111846 : Forces 17 181 16 [1,3,15,0,14,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step141293 : Forces 17 181 17 [1,3,0,15,14,9,0,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step141294 : Forces 17 181 17 [1,3,16,15,14,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step164454 : Forces 17 181 18 [1,3,0,15,14,9,16,0,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164455 : Forces 17 181 18 [1,3,17,15,14,9,16,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step177324 : Forces 17 181 20 [1,3,0,15,14,9,16,17,10,8,0,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step177325 : Forces 17 181 20 [1,3,19,15,14,9,16,17,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 51 ?_
  decide +kernel

theorem step177326 : Forces 17 181 20 [1,3,0,15,14,9,16,17,10,8,19,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step177327 : Forces 17 181 20 [1,3,0,15,14,9,16,17,10,8,0,12,19,6,5,2] [] Required := by
  refine collision 5 7 12 14 25 ?_
  decide +kernel

theorem step174622 : Forces 17 181 19 [1,3,0,15,14,9,16,17,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177326⟩, True.intro⟩, step177327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164456 : Forces 17 181 18 [1,3,0,15,14,9,16,17,10,8,0,12,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174622
  decide +kernel

theorem step164457 : Forces 17 181 18 [1,3,0,15,14,9,16,0,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step164458 : Forces 17 181 18 [1,3,0,15,14,9,16,0,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141295 : Forces 17 181 17 [1,3,0,15,14,9,16,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164456⟩, True.intro⟩, True.intro⟩, step164457⟩, True.intro⟩, step164458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164459 : Forces 17 181 18 [1,3,0,15,14,9,0,16,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164460 : Forces 17 181 18 [1,3,17,15,14,9,0,16,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10a0d61d356a18b48b5a0a94730839439c8),(1,p 0x10a0d61d316a18b48b5a0a92730839439c8)] ?_
  decide +kernel

theorem step164461 : Forces 17 181 18 [1,3,0,15,14,9,17,16,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step164462 : Forces 17 181 18 [1,3,0,15,14,9,0,16,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step164463 : Forces 17 181 18 [1,3,0,15,14,9,0,16,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141296 : Forces 17 181 17 [1,3,0,15,14,9,0,16,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164462⟩, True.intro⟩, step164463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141297 : Forces 17 181 17 [1,3,0,15,14,9,0,0,10,8,16,12,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835639aa32a94730939439c834618830c2),(294,p 0x109cd61544739839ca24418820c2),(1177,p 0x44739c18c6),(588,p 0x39ce)] ?_
  decide +kernel

theorem step141298 : Forces 17 181 17 [1,3,0,15,14,9,0,0,10,8,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111847 : Forces 17 181 16 [1,3,0,15,14,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141295⟩, step141296⟩, True.intro⟩, True.intro⟩, step141297⟩, True.intro⟩, step141298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141299 : Forces 17 181 17 [1,3,0,0,14,9,15,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141300 : Forces 17 181 17 [1,3,16,0,14,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step164464 : Forces 17 181 18 [1,3,0,16,14,9,15,0,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164465 : Forces 17 181 18 [1,3,17,16,14,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step177328 : Forces 17 181 20 [1,3,0,16,14,9,15,17,10,8,0,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step177329 : Forces 17 181 20 [1,3,19,16,14,9,15,17,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 2 4 7 10 35 ?_
  decide +kernel

theorem step177330 : Forces 17 181 20 [1,3,0,16,14,9,15,17,10,8,19,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step177331 : Forces 17 181 20 [1,3,0,16,14,9,15,17,10,8,0,12,19,6,5,2] [] Required := by
  refine collision 6 8 12 16 32 ?_
  decide +kernel

theorem step174623 : Forces 17 181 19 [1,3,0,16,14,9,15,17,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177330⟩, True.intro⟩, step177331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164466 : Forces 17 181 18 [1,3,0,16,14,9,15,17,10,8,0,12,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174623
  decide +kernel

theorem step177332 : Forces 17 181 20 [1,3,0,16,14,9,15,0,10,8,17,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177333 : Forces 17 181 20 [1,3,19,16,14,9,15,0,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step177334 : Forces 17 181 20 [1,3,0,16,14,9,15,19,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step177335 : Forces 17 181 20 [1,3,0,16,14,9,15,0,10,8,17,12,19,6,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step174624 : Forces 17 181 19 [1,3,0,16,14,9,15,0,10,8,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164467 : Forces 17 181 18 [1,3,0,16,14,9,15,0,10,8,17,12,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174624
  decide +kernel

theorem step164468 : Forces 17 181 18 [1,3,0,16,14,9,15,0,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141301 : Forces 17 181 17 [1,3,0,16,14,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164466⟩, True.intro⟩, True.intro⟩, step164467⟩, True.intro⟩, step164468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164469 : Forces 17 181 18 [1,3,0,0,14,9,15,16,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164470 : Forces 17 181 18 [1,3,17,0,14,9,15,16,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step164471 : Forces 17 181 18 [1,3,0,17,14,9,15,16,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step164472 : Forces 17 181 18 [1,3,0,0,14,9,15,16,10,8,17,12,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1ad49134618830c2),(1282,p 0x1ad6891c318818c2),(1538,p 0x2108)] ?_
  decide +kernel

theorem step164473 : Forces 17 181 18 [1,3,0,0,14,9,15,16,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141302 : Forces 17 181 17 [1,3,0,0,14,9,15,16,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164470⟩, step164471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164472⟩, True.intro⟩, step164473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141303 : Forces 17 181 17 [1,3,0,0,14,9,15,0,10,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141304 : Forces 17 181 17 [1,3,0,0,14,9,15,0,10,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111848 : Forces 17 181 16 [1,3,0,0,14,9,15,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141300⟩, step141301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141302⟩, True.intro⟩, True.intro⟩, step141303⟩, True.intro⟩, step141304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141305 : Forces 17 181 17 [1,3,0,0,14,9,0,15,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141306 : Forces 17 181 17 [1,3,16,0,14,9,0,15,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step164474 : Forces 17 181 18 [1,3,0,16,14,9,0,15,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164475 : Forces 17 181 18 [1,3,17,16,14,9,0,15,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 2 4 7 10 33 ?_
  decide +kernel

theorem step177336 : Forces 17 181 20 [1,3,0,16,14,9,17,15,10,8,0,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step177337 : Forces 17 181 20 [1,3,19,16,14,9,17,15,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 23 ?_
  decide +kernel

theorem step177338 : Forces 17 181 20 [1,3,0,16,14,9,17,15,10,8,19,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step177339 : Forces 17 181 20 [1,3,0,16,14,9,17,15,10,8,0,12,19,6,5,2] [] Required := by
  refine collision 6 8 12 16 32 ?_
  decide +kernel

theorem step174625 : Forces 17 181 19 [1,3,0,16,14,9,17,15,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177338⟩, True.intro⟩, step177339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164476 : Forces 17 181 18 [1,3,0,16,14,9,17,15,10,8,0,12,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174625
  decide +kernel

theorem step164477 : Forces 17 181 18 [1,3,0,16,14,9,0,15,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step164478 : Forces 17 181 18 [1,3,0,16,14,9,0,15,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141307 : Forces 17 181 17 [1,3,0,16,14,9,0,15,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164477⟩, True.intro⟩, step164478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141308 : Forces 17 181 17 [1,3,0,0,14,9,16,15,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step141309 : Forces 17 181 17 [1,3,0,0,14,9,0,15,10,8,16,12,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835841ab1ad51728e612728f34618830c2),(370,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step141310 : Forces 17 181 17 [1,3,0,0,14,9,0,15,10,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e612728f34618830c2),(4,p 0x426ad4316916b41728e610728f34618830c2),(12,p 0x3a6ad4316916b41524e610728f34518828c2),(8,p 0x19316a16b49320e60e728b24418820c2),(4,p 0x64b5a888e73091c318818c2),(2,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111849 : Forces 17 181 16 [1,3,0,0,14,9,0,15,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141306⟩, step141307⟩, True.intro⟩, True.intro⟩, step141308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141309⟩, True.intro⟩, step141310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111850 : Forces 17 181 16 [1,3,0,0,14,9,0,0,10,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111851 : Forces 17 181 16 [1,3,0,0,14,9,0,0,10,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89565 : Forces 17 181 15 [1,3,0,0,14,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111846⟩, step111847⟩, True.intro⟩, True.intro⟩, step111848⟩, step111849⟩, True.intro⟩, True.intro⟩, step111850⟩, True.intro⟩, step111851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111852 : Forces 17 181 16 [1,3,0,0,0,9,14,0,10,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step111853 : Forces 17 181 16 [1,3,15,0,0,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step141311 : Forces 17 181 17 [1,3,0,15,0,9,14,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step141312 : Forces 17 181 17 [1,3,16,15,0,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step164479 : Forces 17 181 18 [1,3,0,15,16,9,14,0,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164480 : Forces 17 181 18 [1,3,17,15,16,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step164481 : Forces 17 181 18 [1,3,0,15,16,9,14,17,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step164482 : Forces 17 181 18 [1,3,0,15,16,9,14,0,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164483 : Forces 17 181 18 [1,3,0,15,16,9,14,0,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141313 : Forces 17 181 17 [1,3,0,15,16,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164481⟩, True.intro⟩, True.intro⟩, step164482⟩, True.intro⟩, step164483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141314 : Forces 17 181 17 [1,3,0,15,0,9,14,16,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(213,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(1064,p 0x2139ac3262d42d691e314824418820c2),(425,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step141315 : Forces 17 181 17 [1,3,0,15,0,9,14,0,10,8,16,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac2a4a0e21061e314824418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step141316 : Forces 17 181 17 [1,3,0,15,0,9,14,0,10,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step111854 : Forces 17 181 16 [1,3,0,15,0,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141312⟩, True.intro⟩, step141313⟩, True.intro⟩, True.intro⟩, step141314⟩, True.intro⟩, True.intro⟩, step141315⟩, True.intro⟩, step141316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141317 : Forces 17 181 17 [1,3,0,0,15,9,14,0,10,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141318 : Forces 17 181 17 [1,3,16,0,15,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step164484 : Forces 17 181 18 [1,3,0,16,15,9,14,0,10,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164485 : Forces 17 181 18 [1,3,17,16,15,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step164486 : Forces 17 181 18 [1,3,0,16,15,9,14,17,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step177340 : Forces 17 181 20 [1,3,0,16,15,9,14,0,10,8,17,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177341 : Forces 17 181 20 [1,3,19,16,15,9,14,0,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 35 ?_
  decide +kernel

theorem step177342 : Forces 17 181 20 [1,3,0,16,15,9,14,19,10,8,17,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step177343 : Forces 17 181 20 [1,3,0,16,15,9,14,0,10,8,17,12,19,6,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step174626 : Forces 17 181 19 [1,3,0,16,15,9,14,0,10,8,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164487 : Forces 17 181 18 [1,3,0,16,15,9,14,0,10,8,17,12,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174626
  decide +kernel

theorem step164488 : Forces 17 181 18 [1,3,0,16,15,9,14,0,10,8,0,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141319 : Forces 17 181 17 [1,3,0,16,15,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164486⟩, True.intro⟩, True.intro⟩, step164487⟩, True.intro⟩, step164488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141320 : Forces 17 181 17 [1,3,0,0,15,9,14,16,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x10a0d619316a18b48d24418820c2),(2,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step141321 : Forces 17 181 17 [1,3,0,0,15,9,14,0,10,8,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141322 : Forces 17 181 17 [1,3,0,0,15,9,14,0,10,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111855 : Forces 17 181 16 [1,3,0,0,15,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141318⟩, step141319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141320⟩, True.intro⟩, True.intro⟩, step141321⟩, True.intro⟩, step141322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111856 : Forces 17 181 16 [1,3,0,0,0,9,14,15,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x427b5864c5a862d23cd24418820c2),(1428,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step111857 : Forces 17 181 16 [1,3,0,0,0,9,14,0,10,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step111858 : Forces 17 181 16 [1,3,0,0,0,9,14,0,10,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89566 : Forces 17 181 15 [1,3,0,0,0,9,14,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111853⟩, step111854⟩, step111855⟩, True.intro⟩, True.intro⟩, step111856⟩, True.intro⟩, True.intro⟩, step111857⟩, True.intro⟩, step111858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111859 : Forces 17 181 16 [1,3,0,0,0,9,0,14,10,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step111860 : Forces 17 181 16 [1,3,15,0,0,9,0,14,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step111861 : Forces 17 181 16 [1,3,0,15,0,9,0,14,10,8,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(238,p 0x2141ac4272d4356918b41728e626394834618830c2),(238,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(714,p 0x109cd619316a16b49320e61e314824418820c2),(715,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step111862 : Forces 17 181 16 [1,3,0,0,15,9,0,14,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step111863 : Forces 17 181 16 [1,3,0,0,0,9,15,14,10,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step111864 : Forces 17 181 16 [1,3,0,0,0,9,0,14,10,8,15,12,0,6,5,2] [] Required := by
  refine priced 9997 [(504,p 0x10a0d6106ac7b5435a92e51cc4cf34618830c2),(168,p 0x42835835ab2a49cc3cd24418820c2),(420,p 0xd6b439ce2c91c318818c2),(1681,p 0x739c59218c6)] ?_
  decide +kernel

theorem step111865 : Forces 17 181 16 [1,3,0,0,0,9,0,14,10,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d231682e51cc4cf34618830c2),(4,p 0x84d5a862d22d682e51cc44f34618830c2),(12,p 0x74d5a862d22d682a49cc44f34518828c2),(8,p 0x3262d42d692641cc3cb24418820c2),(4,p 0x192d6a2239cc3491c318818c2),(2,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step89567 : Forces 17 181 15 [1,3,0,0,0,9,0,14,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111860⟩, step111861⟩, step111862⟩, True.intro⟩, step111863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111864⟩, True.intro⟩, step111865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89568 : Forces 17 181 15 [1,3,0,0,0,9,0,0,10,8,14,12,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step89569 : Forces 17 181 15 [1,3,0,0,0,9,0,0,10,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71574 : Forces 17 181 14 [1,3,0,0,0,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89563⟩, step89564⟩, step89565⟩, True.intro⟩, step89566⟩, step89567⟩, True.intro⟩, True.intro⟩, step89568⟩, True.intro⟩, step89569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53268 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71574
  decide +kernel

theorem step53269 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,8,0,0,12,6,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step11940 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a32cae59cc4d134618830c2),(741,p 0x10b66316318a2eaa241cc3cd24418820c2),(370,p 0x6d9318b2a89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step53270 : Forces 17 181 13 [1,3,0,0,0,9,0,0,0,8,0,10,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32cae51cc4cf34618830c2),(4,p 0x10a0d621356a32bae51cc44f34618830c2),(12,p 0x10a0d61d356a32baa49cc44f34518828c2),(8,p 0x109ad619316a2eaa641cc3cb24418820c2),(4,p 0x1ad6992d6a2a8a239cc3491c318818c2),(2,p 0x1ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53271 : Forces 17 181 13 [1,3,12,0,0,9,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

end Pure17L181
