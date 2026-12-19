import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89594 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step89595 : Forces 17 181 15 [1,3,14,0,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step111936 : Forces 17 181 16 [1,3,0,14,0,9,0,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step111937 : Forces 17 181 16 [1,3,15,14,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step111938 : Forces 17 181 16 [1,3,0,14,15,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(1,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(1,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step141443 : Forces 17 181 17 [1,3,0,14,0,9,15,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step141444 : Forces 17 181 17 [1,3,16,14,0,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x10a0d619316a2e525025271e3148),(2,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step164629 : Forces 17 181 18 [1,3,0,14,16,9,15,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164630 : Forces 17 181 18 [1,3,17,14,16,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a5250),(3333,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step164631 : Forces 17 181 18 [1,3,0,14,16,9,15,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164632 : Forces 17 181 18 [1,3,0,14,16,9,15,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164633 : Forces 17 181 18 [1,3,0,14,16,9,15,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141445 : Forces 17 181 17 [1,3,0,14,16,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164631⟩, True.intro⟩, step164632⟩, True.intro⟩, step164633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141446 : Forces 17 181 17 [1,3,0,14,0,9,15,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141447 : Forces 17 181 17 [1,3,0,14,0,9,15,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141448 : Forces 17 181 17 [1,3,0,14,0,9,15,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111939 : Forces 17 181 16 [1,3,0,14,0,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141444⟩, True.intro⟩, step141445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141446⟩, True.intro⟩, step141447⟩, True.intro⟩, step141448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141449 : Forces 17 181 17 [1,3,0,14,0,9,0,12,15,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step141450 : Forces 17 181 17 [1,3,16,14,0,9,0,12,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a16b49120e61e3148),(1666,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step164634 : Forces 17 181 18 [1,3,0,14,16,9,0,12,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164635 : Forces 17 181 18 [1,3,17,14,16,9,0,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step174675 : Forces 17 181 19 [1,3,0,14,16,9,17,12,15,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174676 : Forces 17 181 19 [1,3,18,14,16,9,17,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 35 ?_
  decide +kernel

theorem step174677 : Forces 17 181 19 [1,3,0,14,16,9,17,12,15,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step174678 : Forces 17 181 19 [1,3,0,14,16,9,17,12,15,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step164636 : Forces 17 181 18 [1,3,0,14,16,9,17,12,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174677⟩, True.intro⟩, step174678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164637 : Forces 17 181 18 [1,3,0,14,16,9,0,12,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164638 : Forces 17 181 18 [1,3,0,14,16,9,0,12,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141451 : Forces 17 181 17 [1,3,0,14,16,9,0,12,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164637⟩, True.intro⟩, step164638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164639 : Forces 17 181 18 [1,3,0,14,0,9,16,12,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164640 : Forces 17 181 18 [1,3,17,14,0,9,16,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step174679 : Forces 17 181 19 [1,3,0,14,17,9,16,12,15,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174680 : Forces 17 181 19 [1,3,18,14,17,9,16,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 35 ?_
  decide +kernel

theorem step174681 : Forces 17 181 19 [1,3,0,14,17,9,16,12,15,8,18,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step174682 : Forces 17 181 19 [1,3,0,14,17,9,16,12,15,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164641 : Forces 17 181 18 [1,3,0,14,17,9,16,12,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174681⟩, True.intro⟩, step174682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164642 : Forces 17 181 18 [1,3,0,14,0,9,16,12,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164643 : Forces 17 181 18 [1,3,0,14,0,9,16,12,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step141452 : Forces 17 181 17 [1,3,0,14,0,9,16,12,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164640⟩, True.intro⟩, step164641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164642⟩, True.intro⟩, step164643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141453 : Forces 17 181 17 [1,3,0,14,0,9,0,12,15,8,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51728e622394834618830c2),(715,p 0xe738529418c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step141454 : Forces 17 181 17 [1,3,0,14,0,9,0,12,15,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step111940 : Forces 17 181 16 [1,3,0,14,0,9,0,12,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141450⟩, True.intro⟩, step141451⟩, True.intro⟩, step141452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141453⟩, True.intro⟩, step141454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111941 : Forces 17 181 16 [1,3,0,14,0,9,0,12,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(238,p 0x2141ac20d58e6a8c98941528e622394834618830c2),(238,p 0x12948739c294a1c318818c2),(715,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step111942 : Forces 17 181 16 [1,3,0,14,0,9,0,12,0,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step89596 : Forces 17 181 15 [1,3,0,14,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111937⟩, True.intro⟩, step111938⟩, True.intro⟩, step111939⟩, True.intro⟩, step111940⟩, True.intro⟩, step111941⟩, True.intro⟩, step111942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111943 : Forces 17 181 16 [1,3,0,0,14,9,0,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111944 : Forces 17 181 16 [1,3,15,0,14,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step111945 : Forces 17 181 16 [1,3,0,15,14,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(1,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(1,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step141455 : Forces 17 181 17 [1,3,0,0,14,9,15,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step164644 : Forces 17 181 18 [1,3,16,0,14,9,15,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step164645 : Forces 17 181 18 [1,3,16,17,14,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step174683 : Forces 17 181 19 [1,3,16,0,14,9,15,12,17,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174684 : Forces 17 181 19 [1,3,16,18,14,9,15,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 37 ?_
  decide +kernel

theorem step174685 : Forces 17 181 19 [1,3,16,0,14,9,15,12,17,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step174686 : Forces 17 181 19 [1,3,16,0,14,9,15,12,17,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164646 : Forces 17 181 18 [1,3,16,0,14,9,15,12,17,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174685⟩, True.intro⟩, step174686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164647 : Forces 17 181 18 [1,3,16,0,14,9,15,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164648 : Forces 17 181 18 [1,3,16,0,14,9,15,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141456 : Forces 17 181 17 [1,3,16,0,14,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164646⟩, True.intro⟩, step164647⟩, True.intro⟩, step164648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164649 : Forces 17 181 18 [1,3,0,16,14,9,15,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164650 : Forces 17 181 18 [1,3,17,16,14,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step174687 : Forces 17 181 19 [1,3,0,16,14,9,15,12,17,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174688 : Forces 17 181 19 [1,3,18,16,14,9,15,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 37 ?_
  decide +kernel

theorem step174689 : Forces 17 181 19 [1,3,0,16,14,9,15,12,17,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step174690 : Forces 17 181 19 [1,3,0,16,14,9,15,12,17,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164651 : Forces 17 181 18 [1,3,0,16,14,9,15,12,17,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174689⟩, True.intro⟩, step174690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164652 : Forces 17 181 18 [1,3,0,16,14,9,15,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164653 : Forces 17 181 18 [1,3,0,16,14,9,15,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141457 : Forces 17 181 17 [1,3,0,16,14,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164651⟩, True.intro⟩, step164652⟩, True.intro⟩, step164653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141458 : Forces 17 181 17 [1,3,0,0,14,9,15,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141459 : Forces 17 181 17 [1,3,0,0,14,9,15,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141460 : Forces 17 181 17 [1,3,0,0,14,9,15,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111946 : Forces 17 181 16 [1,3,0,0,14,9,15,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141456⟩, step141457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141458⟩, True.intro⟩, step141459⟩, True.intro⟩, step141460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111947 : Forces 17 181 16 [1,3,0,0,14,9,0,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111948 : Forces 17 181 16 [1,3,0,0,14,9,0,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111949 : Forces 17 181 16 [1,3,0,0,14,9,0,12,0,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89597 : Forces 17 181 15 [1,3,0,0,14,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111944⟩, step111945⟩, True.intro⟩, True.intro⟩, step111946⟩, True.intro⟩, step111947⟩, True.intro⟩, step111948⟩, True.intro⟩, step111949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111950 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step111951 : Forces 17 181 16 [1,3,15,0,0,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step141461 : Forces 17 181 17 [1,3,0,15,0,9,14,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step141462 : Forces 17 181 17 [1,3,16,15,0,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step164654 : Forces 17 181 18 [1,3,0,15,16,9,14,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164655 : Forces 17 181 18 [1,3,17,15,16,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step164656 : Forces 17 181 18 [1,3,0,15,16,9,14,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164657 : Forces 17 181 18 [1,3,0,15,16,9,14,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164658 : Forces 17 181 18 [1,3,0,15,16,9,14,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141463 : Forces 17 181 17 [1,3,0,15,16,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164656⟩, True.intro⟩, step164657⟩, True.intro⟩, step164658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164659 : Forces 17 181 18 [1,3,0,15,0,9,14,12,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164660 : Forces 17 181 18 [1,3,17,15,0,9,14,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 36 ?_
  decide +kernel

theorem step164661 : Forces 17 181 18 [1,3,0,15,17,9,14,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step164662 : Forces 17 181 18 [1,3,0,15,0,9,14,12,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164663 : Forces 17 181 18 [1,3,0,15,0,9,14,12,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step141464 : Forces 17 181 17 [1,3,0,15,0,9,14,12,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164660⟩, True.intro⟩, step164661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164662⟩, True.intro⟩, step164663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141465 : Forces 17 181 17 [1,3,0,15,0,9,14,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141466 : Forces 17 181 17 [1,3,0,15,0,9,14,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step111952 : Forces 17 181 16 [1,3,0,15,0,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141462⟩, True.intro⟩, step141463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141464⟩, True.intro⟩, step141465⟩, True.intro⟩, step141466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141467 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step164664 : Forces 17 181 18 [1,3,16,0,15,9,14,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step164665 : Forces 17 181 18 [1,3,16,17,15,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x109ed619316a2a5250),(4285,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step164666 : Forces 17 181 18 [1,3,16,0,15,9,14,12,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x8506b0c98b50b5a468841842082102),(556,p 0x735a64b5a82108),(2777,p 0xb5ac2108)] ?_
  decide +kernel

theorem step164667 : Forces 17 181 18 [1,3,16,0,15,9,14,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164668 : Forces 17 181 18 [1,3,16,0,15,9,14,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141468 : Forces 17 181 17 [1,3,16,0,15,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164666⟩, True.intro⟩, step164667⟩, True.intro⟩, step164668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164669 : Forces 17 181 18 [1,3,0,16,15,9,14,12,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step174691 : Forces 17 181 19 [1,3,17,16,15,9,14,12,0,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step174692 : Forces 17 181 19 [1,3,17,16,15,9,14,12,18,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step174693 : Forces 17 181 19 [1,3,17,16,15,9,14,12,0,8,18,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step174694 : Forces 17 181 19 [1,3,17,16,15,9,14,12,0,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164670 : Forces 17 181 18 [1,3,17,16,15,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174692⟩, True.intro⟩, step174693⟩, True.intro⟩, step174694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174695 : Forces 17 181 19 [1,3,0,16,15,9,14,12,17,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174696 : Forces 17 181 19 [1,3,18,16,15,9,14,12,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 37 ?_
  decide +kernel

theorem step174697 : Forces 17 181 19 [1,3,0,16,15,9,14,12,17,8,18,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step174698 : Forces 17 181 19 [1,3,0,16,15,9,14,12,17,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164671 : Forces 17 181 18 [1,3,0,16,15,9,14,12,17,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174697⟩, True.intro⟩, step174698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164672 : Forces 17 181 18 [1,3,0,16,15,9,14,12,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164673 : Forces 17 181 18 [1,3,0,16,15,9,14,12,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141469 : Forces 17 181 17 [1,3,0,16,15,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164671⟩, True.intro⟩, step164672⟩, True.intro⟩, step164673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141470 : Forces 17 181 17 [1,3,0,0,15,9,14,12,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step141471 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141472 : Forces 17 181 17 [1,3,0,0,15,9,14,12,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step111953 : Forces 17 181 16 [1,3,0,0,15,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141468⟩, step141469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141470⟩, True.intro⟩, step141471⟩, True.intro⟩, step141472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111954 : Forces 17 181 16 [1,3,0,0,0,9,14,12,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step111955 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step111956 : Forces 17 181 16 [1,3,0,0,0,9,14,12,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step89598 : Forces 17 181 15 [1,3,0,0,0,9,14,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111951⟩, step111952⟩, step111953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111954⟩, True.intro⟩, step111955⟩, True.intro⟩, step111956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111957 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step111958 : Forces 17 181 16 [1,3,15,0,0,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step141473 : Forces 17 181 17 [1,3,0,15,0,9,0,12,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step141474 : Forces 17 181 17 [1,3,16,15,0,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step164674 : Forces 17 181 18 [1,3,0,15,16,9,0,12,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step174699 : Forces 17 181 19 [1,3,17,15,16,9,0,12,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c8),(4,p 0x10a0d621356a18b48b5a0b94730839439c8),(12,p 0x10a0d61d356a18b48b5a0a92730839439c8),(8,p 0x426b5864c5a85ad24c839839ca),(4,p 0x1ad6992d6a2239cc),(2,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step174700 : Forces 17 181 19 [1,3,17,15,16,9,18,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 52 ?_
  decide +kernel

theorem step174701 : Forces 17 181 19 [1,3,17,15,16,9,0,12,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step174702 : Forces 17 181 19 [1,3,17,15,16,9,0,12,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164675 : Forces 17 181 18 [1,3,17,15,16,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174701⟩, True.intro⟩, step174702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164676 : Forces 17 181 18 [1,3,0,15,16,9,17,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step164677 : Forces 17 181 18 [1,3,0,15,16,9,0,12,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164678 : Forces 17 181 18 [1,3,0,15,16,9,0,12,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141475 : Forces 17 181 17 [1,3,0,15,16,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164677⟩, True.intro⟩, step164678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164679 : Forces 17 181 18 [1,3,0,15,0,9,16,12,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164680 : Forces 17 181 18 [1,3,17,15,0,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d42d691e3148),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step164681 : Forces 17 181 18 [1,3,0,15,17,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step164682 : Forces 17 181 18 [1,3,0,15,0,9,16,12,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164683 : Forces 17 181 18 [1,3,0,15,0,9,16,12,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step141476 : Forces 17 181 17 [1,3,0,15,0,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164680⟩, True.intro⟩, step164681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164682⟩, True.intro⟩, step164683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141477 : Forces 17 181 17 [1,3,0,15,0,9,0,12,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step141478 : Forces 17 181 17 [1,3,0,15,0,9,0,12,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111959 : Forces 17 181 16 [1,3,0,15,0,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141474⟩, True.intro⟩, step141475⟩, True.intro⟩, step141476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141477⟩, True.intro⟩, step141478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141479 : Forces 17 181 17 [1,3,0,0,15,9,0,12,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141480 : Forces 17 181 17 [1,3,16,0,15,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(179,p 0x10a0d621396a18b48c5a0a94730839478c41862083102),(892,p 0x8506b0c98b50b5a4990730739468841842082102),(358,p 0x35ad325ad43c73982108),(1964,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step164684 : Forces 17 181 18 [1,3,0,16,15,9,0,12,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step174703 : Forces 17 181 19 [1,3,17,16,15,9,0,12,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c8),(4,p 0x10a0d621356a18b48b5a0b94730839439c8),(12,p 0x10a0d61d356a18b48b5a0a92730839439c8),(8,p 0x426b5864c5a85ad24c839839ca),(4,p 0x1ad6992d6a2239cc),(2,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step174704 : Forces 17 181 19 [1,3,17,16,15,9,18,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 52 ?_
  decide +kernel

theorem step174705 : Forces 17 181 19 [1,3,17,16,15,9,0,12,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step174706 : Forces 17 181 19 [1,3,17,16,15,9,0,12,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164685 : Forces 17 181 18 [1,3,17,16,15,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174705⟩, True.intro⟩, step174706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164686 : Forces 17 181 18 [1,3,0,16,15,9,17,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step164687 : Forces 17 181 18 [1,3,0,16,15,9,0,12,14,8,17,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8b94730939439c834618830c2),(715,p 0x739c18c6)] ?_
  decide +kernel

theorem step164688 : Forces 17 181 18 [1,3,0,16,15,9,0,12,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141481 : Forces 17 181 17 [1,3,0,16,15,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164687⟩, True.intro⟩, step164688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164689 : Forces 17 181 18 [1,3,0,0,15,9,16,12,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step174707 : Forces 17 181 19 [1,3,17,0,15,9,16,12,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174708 : Forces 17 181 19 [1,3,17,18,15,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 50 ?_
  decide +kernel

theorem step174709 : Forces 17 181 19 [1,3,17,0,15,9,16,12,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step174710 : Forces 17 181 19 [1,3,17,0,15,9,16,12,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step164690 : Forces 17 181 18 [1,3,17,0,15,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174709⟩, True.intro⟩, step174710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174711 : Forces 17 181 19 [1,3,0,17,15,9,16,12,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174712 : Forces 17 181 19 [1,3,18,17,15,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174713 : Forces 17 181 19 [1,3,0,17,15,9,16,12,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step174714 : Forces 17 181 19 [1,3,0,17,15,9,16,12,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step164691 : Forces 17 181 18 [1,3,0,17,15,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174713⟩, True.intro⟩, step174714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164692 : Forces 17 181 18 [1,3,0,0,15,9,16,12,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164693 : Forces 17 181 18 [1,3,0,0,15,9,16,12,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step141482 : Forces 17 181 17 [1,3,0,0,15,9,16,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164690⟩, step164691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164692⟩, True.intro⟩, step164693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141483 : Forces 17 181 17 [1,3,0,0,15,9,0,12,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step141484 : Forces 17 181 17 [1,3,0,0,15,9,0,12,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111960 : Forces 17 181 16 [1,3,0,0,15,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141480⟩, step141481⟩, True.intro⟩, True.intro⟩, step141482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141483⟩, True.intro⟩, step141484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141485 : Forces 17 181 17 [1,3,0,0,0,9,15,12,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step141486 : Forces 17 181 17 [1,3,16,0,0,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x213dac3262d42d691e68841842082102),(667,p 0x1ad6992d6a1a2108),(1333,p 0x2d6b162108)] ?_
  decide +kernel

theorem step164694 : Forces 17 181 18 [1,3,0,16,0,9,15,12,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164695 : Forces 17 181 18 [1,3,17,16,0,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step164696 : Forces 17 181 18 [1,3,0,16,17,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step164697 : Forces 17 181 18 [1,3,0,16,0,9,15,12,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164698 : Forces 17 181 18 [1,3,0,16,0,9,15,12,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step141487 : Forces 17 181 17 [1,3,0,16,0,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164695⟩, True.intro⟩, step164696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164697⟩, True.intro⟩, step164698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164699 : Forces 17 181 18 [1,3,0,0,16,9,15,12,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step174715 : Forces 17 181 19 [1,3,17,0,16,9,15,12,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step174716 : Forces 17 181 19 [1,3,17,18,16,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 10 34 ?_
  decide +kernel

theorem step174717 : Forces 17 181 19 [1,3,17,0,16,9,15,12,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step174718 : Forces 17 181 19 [1,3,17,0,16,9,15,12,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164700 : Forces 17 181 18 [1,3,17,0,16,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174717⟩, True.intro⟩, step174718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174719 : Forces 17 181 19 [1,3,0,17,16,9,15,12,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174720 : Forces 17 181 19 [1,3,18,17,16,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174721 : Forces 17 181 19 [1,3,0,17,16,9,15,12,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step174722 : Forces 17 181 19 [1,3,0,17,16,9,15,12,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164701 : Forces 17 181 18 [1,3,0,17,16,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174721⟩, True.intro⟩, step174722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164702 : Forces 17 181 18 [1,3,0,0,16,9,15,12,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164703 : Forces 17 181 18 [1,3,0,0,16,9,15,12,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 40 ?_
  decide +kernel

theorem step141488 : Forces 17 181 17 [1,3,0,0,16,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164700⟩, step164701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164702⟩, True.intro⟩, step164703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141489 : Forces 17 181 17 [1,3,0,0,0,9,15,12,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step141490 : Forces 17 181 17 [1,3,0,0,0,9,15,12,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111961 : Forces 17 181 16 [1,3,0,0,0,9,15,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141486⟩, step141487⟩, step141488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141489⟩, True.intro⟩, step141490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111962 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x8506b083563daa2e51cc44f34618830c2),(323,p 0x35ad2239cc3491c318818c2),(967,p 0x739c59218c6),(323,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step111963 : Forces 17 181 16 [1,3,0,0,0,9,0,12,14,8,0,10,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step89599 : Forces 17 181 15 [1,3,0,0,0,9,0,12,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111958⟩, step111959⟩, step111960⟩, True.intro⟩, step111961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111962⟩, True.intro⟩, step111963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89600 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1ed51931282e51cc44f34618830c2),(333,p 0x94a439ce2c91c318818c2),(1000,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step89601 : Forces 17 181 15 [1,3,0,0,0,9,0,12,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71578 : Forces 17 181 14 [1,3,0,0,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89595⟩, step89596⟩, step89597⟩, True.intro⟩, step89598⟩, True.intro⟩, step89599⟩, True.intro⟩, step89600⟩, True.intro⟩, step89601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53275 : Forces 17 181 13 [1,3,0,0,0,9,0,12,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71578
  decide +kernel

end Pure17L181
