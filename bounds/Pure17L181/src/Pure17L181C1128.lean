import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90946 : Forces 17 181 15 [1,3,0,0,0,10,12,0,0,9,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step90947 : Forces 17 181 15 [1,3,14,0,0,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step114827 : Forces 17 181 16 [1,3,0,14,0,10,12,0,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114828 : Forces 17 181 16 [1,3,15,14,0,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step114829 : Forces 17 181 16 [1,3,0,14,15,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d621356a32b94838a418420a34618830c2),(769,p 0x5ad64c842018c6),(770,p 0x264210)] ?_
  decide +kernel

theorem step145703 : Forces 17 181 17 [1,3,0,14,0,10,12,15,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145704 : Forces 17 181 17 [1,3,16,14,0,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(714,p 0x10a0d619316a2e525025271e3148),(715,p 0x84e6b0c98b51525281a2948),(3571,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step167980 : Forces 17 181 18 [1,3,0,14,16,10,12,15,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step167981 : Forces 17 181 18 [1,3,17,14,16,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x42835884e5a8c98940a49c524c),(667,p 0x2141ac3262d45ca4a04a4e),(2000,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step167982 : Forces 17 181 18 [1,3,0,14,16,10,12,15,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step167983 : Forces 17 181 18 [1,3,0,14,16,10,12,15,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step167984 : Forces 17 181 18 [1,3,0,14,16,10,12,15,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145705 : Forces 17 181 17 [1,3,0,14,16,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167982⟩, True.intro⟩, step167983⟩, True.intro⟩, step167984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145706 : Forces 17 181 17 [1,3,0,14,0,10,12,15,16,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145707 : Forces 17 181 17 [1,3,0,14,0,10,12,15,0,9,16,8,0,6,5,2] [] Required := by
  refine priced 10003 [(455,p 0x10a0d6106ac735464c4a0524e292622394834618830c2),(454,p 0x2141ac2e525025271e314824418820c2),(1818,p 0x12948529418c6)] ?_
  decide +kernel

theorem step145708 : Forces 17 181 17 [1,3,0,14,0,10,12,15,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step114830 : Forces 17 181 16 [1,3,0,14,0,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145704⟩, True.intro⟩, step145705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145706⟩, True.intro⟩, step145707⟩, True.intro⟩, step145708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145709 : Forces 17 181 17 [1,3,0,14,0,10,12,0,15,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145710 : Forces 17 181 17 [1,3,16,14,0,10,12,0,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d692a4a0e21061e3148),(2,p 0x16b588420294a)] ?_
  decide +kernel

theorem step167985 : Forces 17 181 18 [1,3,0,14,16,10,12,0,15,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step167986 : Forces 17 181 18 [1,3,17,14,16,10,12,0,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d254a41c420c),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step176103 : Forces 17 181 19 [1,3,0,14,16,10,12,17,15,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step176104 : Forces 17 181 19 [1,3,18,14,16,10,12,17,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 32 ?_
  decide +kernel

theorem step176105 : Forces 17 181 19 [1,3,0,14,16,10,12,17,15,9,18,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step176106 : Forces 17 181 19 [1,3,0,14,16,10,12,17,15,9,0,8,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step167987 : Forces 17 181 18 [1,3,0,14,16,10,12,17,15,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176105⟩, True.intro⟩, step176106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167988 : Forces 17 181 18 [1,3,0,14,16,10,12,0,15,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step167989 : Forces 17 181 18 [1,3,0,14,16,10,12,0,15,9,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145711 : Forces 17 181 17 [1,3,0,14,16,10,12,0,15,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167987⟩, True.intro⟩, True.intro⟩, step167988⟩, True.intro⟩, step167989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145712 : Forces 17 181 17 [1,3,0,14,0,10,12,16,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145713 : Forces 17 181 17 [1,3,0,14,0,10,12,0,15,9,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145714 : Forces 17 181 17 [1,3,0,14,0,10,12,0,15,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114831 : Forces 17 181 16 [1,3,0,14,0,10,12,0,15,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145710⟩, True.intro⟩, step145711⟩, True.intro⟩, True.intro⟩, step145712⟩, True.intro⟩, True.intro⟩, step145713⟩, True.intro⟩, step145714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114832 : Forces 17 181 16 [1,3,0,14,0,10,12,0,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8cb2520e290622394834618830c2),(715,p 0x990840529418c6),(714,p 0x4c842018c6)] ?_
  decide +kernel

theorem step114833 : Forces 17 181 16 [1,3,0,14,0,10,12,0,0,9,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step90948 : Forces 17 181 15 [1,3,0,14,0,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114828⟩, True.intro⟩, step114829⟩, True.intro⟩, True.intro⟩, step114830⟩, step114831⟩, True.intro⟩, step114832⟩, True.intro⟩, step114833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114834 : Forces 17 181 16 [1,3,0,0,14,10,12,0,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step114835 : Forces 17 181 16 [1,3,15,0,14,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step114836 : Forces 17 181 16 [1,3,0,15,14,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d621356a32b94838a418420a34618830c2),(769,p 0x5ad64c842018c6),(770,p 0x264210)] ?_
  decide +kernel

theorem step145715 : Forces 17 181 17 [1,3,0,0,14,10,12,15,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145716 : Forces 17 181 17 [1,3,16,0,14,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step167990 : Forces 17 181 18 [1,3,0,16,14,10,12,15,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step167991 : Forces 17 181 18 [1,3,17,16,14,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step176107 : Forces 17 181 19 [1,3,0,16,14,10,12,15,17,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step176108 : Forces 17 181 19 [1,3,18,16,14,10,12,15,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 37 ?_
  decide +kernel

theorem step176109 : Forces 17 181 19 [1,3,0,16,14,10,12,15,17,9,18,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step176110 : Forces 17 181 19 [1,3,0,16,14,10,12,15,17,9,0,8,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step167992 : Forces 17 181 18 [1,3,0,16,14,10,12,15,17,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176109⟩, True.intro⟩, step176110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167993 : Forces 17 181 18 [1,3,0,16,14,10,12,15,0,9,17,8,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167994 : Forces 17 181 18 [1,3,0,16,14,10,12,15,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145717 : Forces 17 181 17 [1,3,0,16,14,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167992⟩, True.intro⟩, step167993⟩, True.intro⟩, step167994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167995 : Forces 17 181 18 [1,3,0,0,14,10,12,15,16,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176111 : Forces 17 181 19 [1,3,17,0,14,10,12,15,16,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176112 : Forces 17 181 19 [1,3,17,18,14,10,12,15,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 52 ?_
  decide +kernel

theorem step176113 : Forces 17 181 19 [1,3,17,0,14,10,12,15,16,9,18,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step176114 : Forces 17 181 19 [1,3,17,0,14,10,12,15,16,9,0,8,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step167996 : Forces 17 181 18 [1,3,17,0,14,10,12,15,16,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176113⟩, True.intro⟩, step176114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167997 : Forces 17 181 18 [1,3,0,17,14,10,12,15,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step167998 : Forces 17 181 18 [1,3,0,0,14,10,12,15,16,9,17,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167999 : Forces 17 181 18 [1,3,0,0,14,10,12,15,16,9,0,8,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step145718 : Forces 17 181 17 [1,3,0,0,14,10,12,15,16,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167996⟩, step167997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167998⟩, True.intro⟩, step167999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145719 : Forces 17 181 17 [1,3,0,0,14,10,12,15,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145720 : Forces 17 181 17 [1,3,0,0,14,10,12,15,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step114837 : Forces 17 181 16 [1,3,0,0,14,10,12,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145716⟩, step145717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145718⟩, True.intro⟩, step145719⟩, True.intro⟩, step145720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114838 : Forces 17 181 16 [1,3,0,0,14,10,12,0,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step114839 : Forces 17 181 16 [1,3,0,0,14,10,12,0,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step114840 : Forces 17 181 16 [1,3,0,0,14,10,12,0,0,9,0,8,15,6,5,2] [] Required := by
  refine collision 4 7 11 16 36 ?_
  decide +kernel

theorem step90949 : Forces 17 181 15 [1,3,0,0,14,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114835⟩, step114836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114837⟩, step114838⟩, True.intro⟩, step114839⟩, True.intro⟩, step114840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114841 : Forces 17 181 16 [1,3,0,0,0,10,12,14,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114842 : Forces 17 181 16 [1,3,15,0,0,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145721 : Forces 17 181 17 [1,3,0,15,0,10,12,14,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145722 : Forces 17 181 17 [1,3,16,15,0,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(714,p 0x10a0d619316a2e525025271e3148),(715,p 0x84e6b0c98b51525281a2948),(3571,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step145723 : Forces 17 181 17 [1,3,0,15,16,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145724 : Forces 17 181 17 [1,3,0,15,0,10,12,14,16,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step168000 : Forces 17 181 18 [1,3,0,15,0,10,12,14,0,9,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step168001 : Forces 17 181 18 [1,3,17,15,0,10,12,14,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step168002 : Forces 17 181 18 [1,3,0,15,17,10,12,14,0,9,16,8,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step168003 : Forces 17 181 18 [1,3,0,15,0,10,12,14,17,9,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step168004 : Forces 17 181 18 [1,3,0,15,0,10,12,14,0,9,16,8,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step145725 : Forces 17 181 17 [1,3,0,15,0,10,12,14,0,9,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168001⟩, True.intro⟩, step168002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145726 : Forces 17 181 17 [1,3,0,15,0,10,12,14,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114843 : Forces 17 181 16 [1,3,0,15,0,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145722⟩, True.intro⟩, step145723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145724⟩, True.intro⟩, step145725⟩, True.intro⟩, step145726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145727 : Forces 17 181 17 [1,3,0,0,15,10,12,14,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145728 : Forces 17 181 17 [1,3,16,0,15,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step168005 : Forces 17 181 18 [1,3,0,16,15,10,12,14,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step168006 : Forces 17 181 18 [1,3,17,16,15,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step168007 : Forces 17 181 18 [1,3,0,16,15,10,12,14,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step168008 : Forces 17 181 18 [1,3,0,16,15,10,12,14,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step168009 : Forces 17 181 18 [1,3,0,16,15,10,12,14,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step145729 : Forces 17 181 17 [1,3,0,16,15,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168007⟩, True.intro⟩, step168008⟩, True.intro⟩, step168009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145730 : Forces 17 181 17 [1,3,0,0,15,10,12,14,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step145731 : Forces 17 181 17 [1,3,0,0,15,10,12,14,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step145732 : Forces 17 181 17 [1,3,0,0,15,10,12,14,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114844 : Forces 17 181 16 [1,3,0,0,15,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145728⟩, step145729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145730⟩, True.intro⟩, step145731⟩, True.intro⟩, step145732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145733 : Forces 17 181 17 [1,3,0,0,0,10,12,14,15,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145734 : Forces 17 181 17 [1,3,16,0,0,10,12,14,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145735 : Forces 17 181 17 [1,3,0,16,0,10,12,14,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145736 : Forces 17 181 17 [1,3,0,0,16,10,12,14,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step145737 : Forces 17 181 17 [1,3,0,0,0,10,12,14,15,9,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145738 : Forces 17 181 17 [1,3,0,0,0,10,12,14,15,9,0,8,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step114845 : Forces 17 181 16 [1,3,0,0,0,10,12,14,15,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145734⟩, step145735⟩, step145736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145737⟩, True.intro⟩, step145738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114846 : Forces 17 181 16 [1,3,0,0,0,10,12,14,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940b49c524c44f34618830c2),(1,p 0xd6b44a522c91c318818c2),(6,p 0x94a459218c6)] ?_
  decide +kernel

theorem step114847 : Forces 17 181 16 [1,3,0,0,0,10,12,14,0,9,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90950 : Forces 17 181 15 [1,3,0,0,0,10,12,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114842⟩, step114843⟩, step114844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114845⟩, True.intro⟩, step114846⟩, True.intro⟩, step114847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114848 : Forces 17 181 16 [1,3,0,0,0,10,12,0,14,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114849 : Forces 17 181 16 [1,3,15,0,0,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step145739 : Forces 17 181 17 [1,3,0,15,0,10,12,0,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145740 : Forces 17 181 17 [1,3,16,15,0,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d692a4a0e21061e3148),(2,p 0x16b588420294a)] ?_
  decide +kernel

theorem step168010 : Forces 17 181 18 [1,3,0,15,16,10,12,0,14,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step176115 : Forces 17 181 19 [1,3,17,15,16,10,12,0,14,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a),(4,p 0x8506b109ab50c5a4b96838a418420a),(12,p 0x8506b0e9ab50c5a4b948389418420a),(8,p 0x426b5864c5a85ad254941c420c),(4,p 0x1ad6992d6a22420e),(2,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step176116 : Forces 17 181 19 [1,3,17,15,16,10,12,18,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 41 ?_
  decide +kernel

theorem step176117 : Forces 17 181 19 [1,3,17,15,16,10,12,0,14,9,18,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step176118 : Forces 17 181 19 [1,3,17,15,16,10,12,0,14,9,0,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step168011 : Forces 17 181 18 [1,3,17,15,16,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176116⟩, True.intro⟩, True.intro⟩, step176117⟩, True.intro⟩, step176118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168012 : Forces 17 181 18 [1,3,0,15,16,10,12,17,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step168013 : Forces 17 181 18 [1,3,0,15,16,10,12,0,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step168014 : Forces 17 181 18 [1,3,0,15,16,10,12,0,14,9,0,8,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145741 : Forces 17 181 17 [1,3,0,15,16,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168012⟩, True.intro⟩, True.intro⟩, step168013⟩, True.intro⟩, step168014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145742 : Forces 17 181 17 [1,3,0,15,0,10,12,16,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145743 : Forces 17 181 17 [1,3,0,15,0,10,12,0,14,9,16,8,0,6,5,2] [] Required := by
  refine priced 10003 [(455,p 0x8506b0835639aa32520e290622394834618830c2),(454,p 0x2141ac2a4a0e21061e314824418820c2),(1818,p 0x10840529418c6)] ?_
  decide +kernel

theorem step145744 : Forces 17 181 17 [1,3,0,15,0,10,12,0,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114850 : Forces 17 181 16 [1,3,0,15,0,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145740⟩, True.intro⟩, step145741⟩, True.intro⟩, True.intro⟩, step145742⟩, True.intro⟩, True.intro⟩, step145743⟩, True.intro⟩, step145744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145745 : Forces 17 181 17 [1,3,0,0,15,10,12,0,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145746 : Forces 17 181 17 [1,3,16,0,15,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step168015 : Forces 17 181 18 [1,3,0,16,15,10,12,0,14,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step168016 : Forces 17 181 18 [1,3,17,16,15,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step168017 : Forces 17 181 18 [1,3,0,16,15,10,12,17,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step168018 : Forces 17 181 18 [1,3,0,16,15,10,12,0,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step168019 : Forces 17 181 18 [1,3,0,16,15,10,12,0,14,9,0,8,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145747 : Forces 17 181 17 [1,3,0,16,15,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168017⟩, True.intro⟩, True.intro⟩, step168018⟩, True.intro⟩, step168019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168020 : Forces 17 181 18 [1,3,0,0,15,10,12,16,14,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176119 : Forces 17 181 19 [1,3,17,0,15,10,12,16,14,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176120 : Forces 17 181 19 [1,3,17,18,15,10,12,16,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step177550 : Forces 17 181 20 [1,3,17,0,15,10,12,16,14,9,18,8,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177551 : Forces 17 181 20 [1,3,17,19,15,10,12,16,14,9,18,8,0,6,5,2] [] Required := by
  refine collision 0 6 7 12 65 ?_
  decide +kernel

theorem step177552 : Forces 17 181 20 [1,3,17,0,15,10,12,16,14,9,18,8,19,6,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step176121 : Forces 17 181 19 [1,3,17,0,15,10,12,16,14,9,18,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step177550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176122 : Forces 17 181 19 [1,3,17,0,15,10,12,16,14,9,0,8,18,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step168021 : Forces 17 181 18 [1,3,17,0,15,10,12,16,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176121⟩, True.intro⟩, step176122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168022 : Forces 17 181 18 [1,3,0,17,15,10,12,16,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step168023 : Forces 17 181 18 [1,3,0,0,15,10,12,16,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step168024 : Forces 17 181 18 [1,3,0,0,15,10,12,16,14,9,0,8,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step145748 : Forces 17 181 17 [1,3,0,0,15,10,12,16,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168021⟩, step168022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168023⟩, True.intro⟩, step168024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145749 : Forces 17 181 17 [1,3,0,0,15,10,12,0,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step145750 : Forces 17 181 17 [1,3,0,0,15,10,12,0,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114851 : Forces 17 181 16 [1,3,0,0,15,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145746⟩, step145747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145748⟩, True.intro⟩, True.intro⟩, step145749⟩, True.intro⟩, step145750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145751 : Forces 17 181 17 [1,3,0,0,0,10,12,15,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145752 : Forces 17 181 17 [1,3,16,0,0,10,12,15,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145753 : Forces 17 181 17 [1,3,0,16,0,10,12,15,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145754 : Forces 17 181 17 [1,3,0,0,16,10,12,15,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step145755 : Forces 17 181 17 [1,3,0,0,0,10,12,15,14,9,16,8,0,6,5,2] [] Required := by
  refine priced 9999 [(339,p 0x2141ac20d5906a86b524cf34618830c2),(508,p 0x4283583cd24418820c2),(170,p 0x6b5a3491c318818c2),(2373,p 0x59218c6)] ?_
  decide +kernel

theorem step145756 : Forces 17 181 17 [1,3,0,0,0,10,12,15,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step114852 : Forces 17 181 16 [1,3,0,0,0,10,12,15,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145752⟩, step145753⟩, step145754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145755⟩, True.intro⟩, step145756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114853 : Forces 17 181 16 [1,3,0,0,0,10,12,0,14,9,15,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114854 : Forces 17 181 16 [1,3,0,0,0,10,12,0,14,9,0,8,15,6,5,2] [] Required := by
  refine collision 8 10 11 13 23 ?_
  decide +kernel

theorem step90951 : Forces 17 181 15 [1,3,0,0,0,10,12,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114849⟩, step114850⟩, step114851⟩, True.intro⟩, True.intro⟩, step114852⟩, True.intro⟩, True.intro⟩, step114853⟩, True.intro⟩, step114854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90952 : Forces 17 181 15 [1,3,0,0,0,10,12,0,0,9,14,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step90953 : Forces 17 181 15 [1,3,0,0,0,10,12,0,0,9,0,8,14,6,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step71747 : Forces 17 181 14 [1,3,0,0,0,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90947⟩, step90948⟩, step90949⟩, True.intro⟩, True.intro⟩, step90950⟩, step90951⟩, True.intro⟩, step90952⟩, True.intro⟩, step90953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53850 : Forces 17 181 13 [1,3,0,0,0,10,12,0,0,9,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71747
  decide +kernel

theorem step90954 : Forces 17 181 15 [1,3,0,0,0,10,0,12,0,9,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90955 : Forces 17 181 15 [1,3,14,0,0,10,0,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step90956 : Forces 17 181 15 [1,3,0,14,0,10,0,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x42835884e5a8c98941528e622414834618830c2),(196,p 0x42835884d5a8c98941528e622394834618830c2),(588,p 0x42835864c5a8b94941320e61e314824418820c2),(1765,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step114855 : Forces 17 181 16 [1,3,0,0,14,10,0,12,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step114856 : Forces 17 181 16 [1,3,15,0,14,10,0,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step114857 : Forces 17 181 16 [1,3,0,15,14,10,0,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(25,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(672,p 0x2141ac426ad464c4a0a94730939441c834618830c2),(24,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(75,p 0x10a0d619316a2e52504c839839ca2c518828c2),(224,p 0x16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step145757 : Forces 17 181 17 [1,3,0,0,14,10,15,12,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145758 : Forces 17 181 17 [1,3,16,0,14,10,15,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b94940949c68841842082102),(3,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145759 : Forces 17 181 17 [1,3,0,16,14,10,15,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x8506b109cb519312814938a4984a4a34618830c2),(715,p 0x94a418c6)] ?_
  decide +kernel

theorem step145760 : Forces 17 181 17 [1,3,0,0,14,10,15,12,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step145761 : Forces 17 181 17 [1,3,0,0,14,10,15,12,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step145762 : Forces 17 181 17 [1,3,0,0,14,10,15,12,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step114858 : Forces 17 181 16 [1,3,0,0,14,10,15,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145758⟩, step145759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145760⟩, True.intro⟩, step145761⟩, True.intro⟩, step145762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114859 : Forces 17 181 16 [1,3,0,0,14,10,0,12,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step114860 : Forces 17 181 16 [1,3,0,0,14,10,0,12,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step114861 : Forces 17 181 16 [1,3,0,0,14,10,0,12,0,9,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step90957 : Forces 17 181 15 [1,3,0,0,14,10,0,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114856⟩, step114857⟩, True.intro⟩, True.intro⟩, step114858⟩, True.intro⟩, step114859⟩, True.intro⟩, step114860⟩, True.intro⟩, step114861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114862 : Forces 17 181 16 [1,3,0,0,0,10,14,12,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114863 : Forces 17 181 16 [1,3,15,0,0,10,14,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step114864 : Forces 17 181 16 [1,3,0,15,0,10,14,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x2141ac4272d464c4a0524e292622414834618830c2),(667,p 0x10a0d619316a2e525025271e314824418820c2),(2000,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step145763 : Forces 17 181 17 [1,3,0,0,15,10,14,12,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145764 : Forces 17 181 17 [1,3,16,0,15,10,14,12,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b94940949c68841842082102),(3,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step168025 : Forces 17 181 18 [1,3,0,16,15,10,14,12,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step168026 : Forces 17 181 18 [1,3,17,16,15,10,14,12,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step168027 : Forces 17 181 18 [1,3,0,16,15,10,14,12,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step168028 : Forces 17 181 18 [1,3,0,16,15,10,14,12,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step168029 : Forces 17 181 18 [1,3,0,16,15,10,14,12,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step145765 : Forces 17 181 17 [1,3,0,16,15,10,14,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168027⟩, True.intro⟩, step168028⟩, True.intro⟩, step168029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145766 : Forces 17 181 17 [1,3,0,0,15,10,14,12,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step145767 : Forces 17 181 17 [1,3,0,0,15,10,14,12,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145768 : Forces 17 181 17 [1,3,0,0,15,10,14,12,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step114865 : Forces 17 181 16 [1,3,0,0,15,10,14,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145764⟩, step145765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145766⟩, True.intro⟩, step145767⟩, True.intro⟩, step145768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114866 : Forces 17 181 16 [1,3,0,0,0,10,14,12,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114867 : Forces 17 181 16 [1,3,0,0,0,10,14,12,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step114868 : Forces 17 181 16 [1,3,0,0,0,10,14,12,0,9,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90958 : Forces 17 181 15 [1,3,0,0,0,10,14,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114863⟩, step114864⟩, step114865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114866⟩, True.intro⟩, step114867⟩, True.intro⟩, step114868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114869 : Forces 17 181 16 [1,3,0,0,0,10,0,12,14,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step114870 : Forces 17 181 16 [1,3,15,0,0,10,0,12,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step114871 : Forces 17 181 16 [1,3,0,15,0,10,0,12,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2141ac426ad4316918b41528e622394834618830c2),(476,p 0x10a0d619316a16b49320e61e314824418820c2),(1429,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step145769 : Forces 17 181 17 [1,3,0,0,15,10,0,12,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step145770 : Forces 17 181 17 [1,3,16,0,15,10,0,12,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x8506b0c98b50c5a4990730739468841842082102),(2,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step145771 : Forces 17 181 17 [1,3,0,16,15,10,0,12,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0d621356a18b48c5a0a94730839439c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step145772 : Forces 17 181 17 [1,3,0,0,15,10,16,12,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step145773 : Forces 17 181 17 [1,3,0,0,15,10,0,12,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step145774 : Forces 17 181 17 [1,3,0,0,15,10,0,12,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 7 10 11 15 35 ?_
  decide +kernel

theorem step114872 : Forces 17 181 16 [1,3,0,0,15,10,0,12,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145770⟩, step145771⟩, True.intro⟩, True.intro⟩, step145772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145773⟩, True.intro⟩, step145774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145775 : Forces 17 181 17 [1,3,0,0,0,10,15,12,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145776 : Forces 17 181 17 [1,3,16,0,0,10,15,12,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145777 : Forces 17 181 17 [1,3,0,16,0,10,15,12,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145778 : Forces 17 181 17 [1,3,0,0,16,10,15,12,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step145779 : Forces 17 181 17 [1,3,0,0,0,10,15,12,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step145780 : Forces 17 181 17 [1,3,0,0,0,10,15,12,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step114873 : Forces 17 181 16 [1,3,0,0,0,10,15,12,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145776⟩, step145777⟩, step145778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145779⟩, True.intro⟩, step145780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114874 : Forces 17 181 16 [1,3,0,0,0,10,0,12,14,9,15,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114875 : Forces 17 181 16 [1,3,0,0,0,10,0,12,14,9,0,8,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90959 : Forces 17 181 15 [1,3,0,0,0,10,0,12,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114870⟩, step114871⟩, step114872⟩, True.intro⟩, step114873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114874⟩, True.intro⟩, step114875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90960 : Forces 17 181 15 [1,3,0,0,0,10,0,12,0,9,14,8,0,6,5,2] [] Required := by
  refine priced 10005 [(580,p 0x42835841ab1ed51931282e51cc4d134618830c2),(145,p 0x2141ac1ad59729282641cc3cd24418820c2),(579,p 0x94a439ce2c91c318818c2),(435,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step90961 : Forces 17 181 15 [1,3,0,0,0,10,0,12,0,9,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71748 : Forces 17 181 14 [1,3,0,0,0,10,0,12,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90955⟩, step90956⟩, step90957⟩, True.intro⟩, step90958⟩, True.intro⟩, step90959⟩, True.intro⟩, step90960⟩, True.intro⟩, step90961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53851 : Forces 17 181 13 [1,3,0,0,0,10,0,12,0,9,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71748
  decide +kernel

end Pure17L181
