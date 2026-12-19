import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90058 : Forces 17 181 15 [1,3,0,0,0,10,12,0,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step90059 : Forces 17 181 15 [1,3,14,0,0,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step113014 : Forces 17 181 16 [1,3,0,14,0,10,12,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113015 : Forces 17 181 16 [1,3,15,14,0,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step143039 : Forces 17 181 17 [1,3,0,14,15,10,12,0,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c96838a4184a0a34618830c2),(4,p 0x10a0d621356a32b96838a418420a34618830c2),(12,p 0x10a0d61d356a32b948389418420a34518828c2),(8,p 0x84d6b0c98b51754941c420c24418820c2),(4,p 0x6b5a64b5a8aa2420e1c318818c2),(2,p 0x6b5a2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step143040 : Forces 17 181 17 [1,3,16,14,15,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d61d356a32b948389418420a)] ?_
  decide +kernel

theorem step165899 : Forces 17 181 18 [1,3,0,14,15,10,12,16,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165900 : Forces 17 181 18 [1,3,17,14,15,10,12,16,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8c96940a49c4a4c)] ?_
  decide +kernel

theorem step165901 : Forces 17 181 18 [1,3,0,14,15,10,12,16,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step165902 : Forces 17 181 18 [1,3,0,14,15,10,12,16,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step165903 : Forces 17 181 18 [1,3,0,14,15,10,12,16,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143041 : Forces 17 181 17 [1,3,0,14,15,10,12,16,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165901⟩, True.intro⟩, step165902⟩, True.intro⟩, step165903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165904 : Forces 17 181 18 [1,3,0,14,15,10,12,0,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165905 : Forces 17 181 18 [1,3,17,14,15,10,12,0,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab50c5a4b948389418420a)] ?_
  decide +kernel

theorem step165906 : Forces 17 181 18 [1,3,0,14,15,10,12,17,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 29 ?_
  decide +kernel

theorem step165907 : Forces 17 181 18 [1,3,0,14,15,10,12,0,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step165908 : Forces 17 181 18 [1,3,0,14,15,10,12,0,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 39 ?_
  decide +kernel

theorem step143042 : Forces 17 181 17 [1,3,0,14,15,10,12,0,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165906⟩, True.intro⟩, True.intro⟩, step165907⟩, True.intro⟩, step165908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143043 : Forces 17 181 17 [1,3,0,14,15,10,12,0,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step143044 : Forces 17 181 17 [1,3,0,14,15,10,12,0,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113016 : Forces 17 181 16 [1,3,0,14,15,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143041⟩, step143042⟩, True.intro⟩, step143043⟩, True.intro⟩, step143044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143045 : Forces 17 181 17 [1,3,0,14,0,10,12,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143046 : Forces 17 181 17 [1,3,16,14,0,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step165909 : Forces 17 181 18 [1,3,0,14,16,10,12,15,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step175333 : Forces 17 181 19 [1,3,17,14,16,10,12,15,0,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step175334 : Forces 17 181 19 [1,3,17,14,16,10,12,15,18,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step175335 : Forces 17 181 19 [1,3,17,14,16,10,12,15,0,8,18,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step175336 : Forces 17 181 19 [1,3,17,14,16,10,12,15,0,8,0,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step165910 : Forces 17 181 18 [1,3,17,14,16,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175334⟩, True.intro⟩, step175335⟩, True.intro⟩, step175336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165911 : Forces 17 181 18 [1,3,0,14,16,10,12,15,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step165912 : Forces 17 181 18 [1,3,0,14,16,10,12,15,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step165913 : Forces 17 181 18 [1,3,0,14,16,10,12,15,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143047 : Forces 17 181 17 [1,3,0,14,16,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165911⟩, True.intro⟩, step165912⟩, True.intro⟩, step165913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165914 : Forces 17 181 18 [1,3,0,14,0,10,12,15,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165915 : Forces 17 181 18 [1,3,17,14,0,10,12,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step165916 : Forces 17 181 18 [1,3,0,14,17,10,12,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step175337 : Forces 17 181 19 [1,3,0,14,0,10,12,15,16,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175338 : Forces 17 181 19 [1,3,18,14,0,10,12,15,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step177470 : Forces 17 181 20 [1,3,0,14,18,10,12,15,16,8,17,9,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177471 : Forces 17 181 20 [1,3,19,14,18,10,12,15,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 6 7 12 65 ?_
  decide +kernel

theorem step177472 : Forces 17 181 20 [1,3,0,14,18,10,12,15,16,8,17,9,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step175339 : Forces 17 181 19 [1,3,0,14,18,10,12,15,16,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175340 : Forces 17 181 19 [1,3,0,14,0,10,12,15,16,8,17,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165917 : Forces 17 181 18 [1,3,0,14,0,10,12,15,16,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175338⟩, True.intro⟩, step175339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165918 : Forces 17 181 18 [1,3,0,14,0,10,12,15,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step143048 : Forces 17 181 17 [1,3,0,14,0,10,12,15,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165915⟩, True.intro⟩, step165916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165917⟩, True.intro⟩, step165918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165919 : Forces 17 181 18 [1,3,0,14,0,10,12,15,0,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step175341 : Forces 17 181 19 [1,3,17,14,0,10,12,15,0,8,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step177473 : Forces 17 181 20 [1,3,17,14,18,10,12,15,0,8,16,9,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a),(4,p 0x2141ac20d58d6a8c96940b49c524c),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c),(8,p 0x426b585ca4a04a4e),(4,p 0xd6b45252),(2,p 0xd6b44a52)] ?_
  decide +kernel

theorem step177474 : Forces 17 181 20 [1,3,17,14,18,10,12,15,19,8,16,9,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 52 ?_
  decide +kernel

theorem step177475 : Forces 17 181 20 [1,3,17,14,18,10,12,15,0,8,16,9,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step175342 : Forces 17 181 19 [1,3,17,14,18,10,12,15,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175343 : Forces 17 181 19 [1,3,17,14,0,10,12,15,18,8,16,9,0,6,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step175344 : Forces 17 181 19 [1,3,17,14,0,10,12,15,0,8,16,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step165920 : Forces 17 181 18 [1,3,17,14,0,10,12,15,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165921 : Forces 17 181 18 [1,3,0,14,17,10,12,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step165922 : Forces 17 181 18 [1,3,0,14,0,10,12,15,17,8,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step165923 : Forces 17 181 18 [1,3,0,14,0,10,12,15,0,8,16,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 37 ?_
  decide +kernel

theorem step143049 : Forces 17 181 17 [1,3,0,14,0,10,12,15,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165920⟩, True.intro⟩, step165921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143050 : Forces 17 181 17 [1,3,0,14,0,10,12,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113017 : Forces 17 181 16 [1,3,0,14,0,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143046⟩, True.intro⟩, step143047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143048⟩, True.intro⟩, step143049⟩, True.intro⟩, step143050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143051 : Forces 17 181 17 [1,3,0,14,0,10,12,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step143052 : Forces 17 181 17 [1,3,16,14,0,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step165924 : Forces 17 181 18 [1,3,0,14,16,10,12,0,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step175345 : Forces 17 181 19 [1,3,17,14,16,10,12,0,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a),(4,p 0x8506b109ab50c5a4b96838a418420a),(12,p 0x8506b0e9ab50c5a4b948389418420a),(8,p 0x426b5864c5a85ad254941c420c),(4,p 0x1ad6992d6a22420e),(2,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step175346 : Forces 17 181 19 [1,3,17,14,16,10,12,18,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 30 ?_
  decide +kernel

theorem step175347 : Forces 17 181 19 [1,3,17,14,16,10,12,0,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step175348 : Forces 17 181 19 [1,3,17,14,16,10,12,0,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step165925 : Forces 17 181 18 [1,3,17,14,16,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175346⟩, True.intro⟩, True.intro⟩, step175347⟩, True.intro⟩, step175348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165926 : Forces 17 181 18 [1,3,0,14,16,10,12,17,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step165927 : Forces 17 181 18 [1,3,0,14,16,10,12,0,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step165928 : Forces 17 181 18 [1,3,0,14,16,10,12,0,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143053 : Forces 17 181 17 [1,3,0,14,16,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165926⟩, True.intro⟩, True.intro⟩, step165927⟩, True.intro⟩, step165928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165929 : Forces 17 181 18 [1,3,0,14,0,10,12,16,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165930 : Forces 17 181 18 [1,3,17,14,0,10,12,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step165931 : Forces 17 181 18 [1,3,0,14,17,10,12,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step175349 : Forces 17 181 19 [1,3,0,14,0,10,12,16,15,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175350 : Forces 17 181 19 [1,3,18,14,0,10,12,16,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step175351 : Forces 17 181 19 [1,3,0,14,18,10,12,16,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 40 ?_
  decide +kernel

theorem step175352 : Forces 17 181 19 [1,3,0,14,0,10,12,16,15,8,17,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165932 : Forces 17 181 18 [1,3,0,14,0,10,12,16,15,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175350⟩, True.intro⟩, step175351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165933 : Forces 17 181 18 [1,3,0,14,0,10,12,16,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143054 : Forces 17 181 17 [1,3,0,14,0,10,12,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165930⟩, True.intro⟩, step165931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165932⟩, True.intro⟩, step165933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165934 : Forces 17 181 18 [1,3,0,14,0,10,12,0,15,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step165935 : Forces 17 181 18 [1,3,17,14,0,10,12,0,15,8,16,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step165936 : Forces 17 181 18 [1,3,0,14,17,10,12,0,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step165937 : Forces 17 181 18 [1,3,0,14,0,10,12,17,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step165938 : Forces 17 181 18 [1,3,0,14,0,10,12,0,15,8,16,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143055 : Forces 17 181 17 [1,3,0,14,0,10,12,0,15,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165935⟩, True.intro⟩, step165936⟩, True.intro⟩, True.intro⟩, step165937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143056 : Forces 17 181 17 [1,3,0,14,0,10,12,0,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113018 : Forces 17 181 16 [1,3,0,14,0,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143052⟩, True.intro⟩, step143053⟩, True.intro⟩, True.intro⟩, step143054⟩, True.intro⟩, True.intro⟩, step143055⟩, True.intro⟩, step143056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143057 : Forces 17 181 17 [1,3,0,14,0,10,12,0,0,8,15,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step143058 : Forces 17 181 17 [1,3,16,14,0,10,12,0,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step143059 : Forces 17 181 17 [1,3,0,14,16,10,12,0,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0d6106ac83546d92d0714830941442083c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step165939 : Forces 17 181 18 [1,3,0,14,0,10,12,16,0,8,15,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step175353 : Forces 17 181 19 [1,3,17,14,0,10,12,16,0,8,15,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step175354 : Forces 17 181 19 [1,3,17,14,18,10,12,16,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step175355 : Forces 17 181 19 [1,3,17,14,0,10,12,16,18,8,15,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 34 ?_
  decide +kernel

theorem step175356 : Forces 17 181 19 [1,3,17,14,0,10,12,16,0,8,15,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step165940 : Forces 17 181 18 [1,3,17,14,0,10,12,16,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165941 : Forces 17 181 18 [1,3,0,14,17,10,12,16,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d5906a8c98940b49c524c3c618830c2),(3,p 0x94a418c6)] ?_
  decide +kernel

theorem step165942 : Forces 17 181 18 [1,3,0,14,0,10,12,16,17,8,15,9,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa22394834618830c2),(1333,p 0x529418c6)] ?_
  decide +kernel

theorem step165943 : Forces 17 181 18 [1,3,0,14,0,10,12,16,0,8,15,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143060 : Forces 17 181 17 [1,3,0,14,0,10,12,16,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165940⟩, True.intro⟩, step165941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143061 : Forces 17 181 17 [1,3,0,14,0,10,12,0,16,8,15,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step143062 : Forces 17 181 17 [1,3,0,14,0,10,12,0,0,8,15,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113019 : Forces 17 181 16 [1,3,0,14,0,10,12,0,0,8,15,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143058⟩, True.intro⟩, step143059⟩, True.intro⟩, True.intro⟩, step143060⟩, step143061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113020 : Forces 17 181 16 [1,3,0,14,0,10,12,0,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step90060 : Forces 17 181 15 [1,3,0,14,0,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113015⟩, True.intro⟩, step113016⟩, True.intro⟩, True.intro⟩, step113017⟩, step113018⟩, True.intro⟩, step113019⟩, True.intro⟩, step113020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113021 : Forces 17 181 16 [1,3,0,0,14,10,12,0,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step113022 : Forces 17 181 16 [1,3,15,0,14,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step143063 : Forces 17 181 17 [1,3,0,15,14,10,12,0,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32c96838a4184a0a34618830c2),(4,p 0x10a0d621356a32b96838a418420a34618830c2),(12,p 0x10a0d61d356a32b948389418420a34518828c2),(8,p 0x84d6b0c98b51754941c420c24418820c2),(4,p 0x6b5a64b5a8aa2420e1c318818c2),(2,p 0x6b5a2d6b2642101c318818c2)] ?_
  decide +kernel

theorem step143064 : Forces 17 181 17 [1,3,16,15,14,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d61d356a32b948389418420a)] ?_
  decide +kernel

theorem step143065 : Forces 17 181 17 [1,3,0,15,14,10,12,16,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(1,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step143066 : Forces 17 181 17 [1,3,0,15,14,10,12,0,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step143067 : Forces 17 181 17 [1,3,0,15,14,10,12,0,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step143068 : Forces 17 181 17 [1,3,0,15,14,10,12,0,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113023 : Forces 17 181 16 [1,3,0,15,14,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143065⟩, step143066⟩, True.intro⟩, step143067⟩, True.intro⟩, step143068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143069 : Forces 17 181 17 [1,3,0,0,14,10,12,15,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143070 : Forces 17 181 17 [1,3,16,0,14,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(208,p 0x8506b109cb5192d2814938a49878c41862083102),(834,p 0x42835864c5a8b94940949c68841842082102),(416,p 0xd6b4c96b50a4a42108),(1875,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step165944 : Forces 17 181 18 [1,3,0,16,14,10,12,15,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165945 : Forces 17 181 18 [1,3,17,16,14,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step165946 : Forces 17 181 18 [1,3,0,16,14,10,12,15,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step165947 : Forces 17 181 18 [1,3,0,16,14,10,12,15,0,8,17,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step165948 : Forces 17 181 18 [1,3,0,16,14,10,12,15,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143071 : Forces 17 181 17 [1,3,0,16,14,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165946⟩, True.intro⟩, step165947⟩, True.intro⟩, step165948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143072 : Forces 17 181 17 [1,3,0,0,14,10,12,15,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step143073 : Forces 17 181 17 [1,3,0,0,14,10,12,15,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step143074 : Forces 17 181 17 [1,3,0,0,14,10,12,15,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113024 : Forces 17 181 16 [1,3,0,0,14,10,12,15,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143070⟩, step143071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143072⟩, True.intro⟩, step143073⟩, True.intro⟩, step143074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143075 : Forces 17 181 17 [1,3,0,0,14,10,12,0,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step143076 : Forces 17 181 17 [1,3,16,0,14,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step165949 : Forces 17 181 18 [1,3,0,16,14,10,12,0,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step165950 : Forces 17 181 18 [1,3,17,16,14,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step165951 : Forces 17 181 18 [1,3,0,16,14,10,12,17,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step165952 : Forces 17 181 18 [1,3,0,16,14,10,12,0,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 40 ?_
  decide +kernel

theorem step165953 : Forces 17 181 18 [1,3,0,16,14,10,12,0,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143077 : Forces 17 181 17 [1,3,0,16,14,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165951⟩, True.intro⟩, True.intro⟩, step165952⟩, True.intro⟩, step165953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165954 : Forces 17 181 18 [1,3,0,0,14,10,12,16,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175357 : Forces 17 181 19 [1,3,17,0,14,10,12,16,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175358 : Forces 17 181 19 [1,3,17,18,14,10,12,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step177476 : Forces 17 181 20 [1,3,17,0,14,10,12,16,15,8,18,9,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177477 : Forces 17 181 20 [1,3,17,19,14,10,12,16,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 50 ?_
  decide +kernel

theorem step177478 : Forces 17 181 20 [1,3,17,0,14,10,12,16,15,8,18,9,19,6,5,2] [] Required := by
  refine collision 8 11 11 16 41 ?_
  decide +kernel

theorem step175359 : Forces 17 181 19 [1,3,17,0,14,10,12,16,15,8,18,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175360 : Forces 17 181 19 [1,3,17,0,14,10,12,16,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165955 : Forces 17 181 18 [1,3,17,0,14,10,12,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175359⟩, True.intro⟩, step175360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165956 : Forces 17 181 18 [1,3,0,17,14,10,12,16,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step175361 : Forces 17 181 19 [1,3,0,0,14,10,12,16,15,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(8,p 0x42835841ab1ad50f34618830c2),(12,p 0x42835839ab1ad50f34518828c2),(8,p 0x109ad60b24418820c2),(6,p 0x1ad6891c318818c2)] ?_
  decide +kernel

theorem step175362 : Forces 17 181 19 [1,3,18,0,14,10,12,16,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step175363 : Forces 17 181 19 [1,3,0,18,14,10,12,16,15,8,17,9,0,6,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141ac20d5906a86b523c718838c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175364 : Forces 17 181 19 [1,3,0,0,14,10,12,16,15,8,17,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step165957 : Forces 17 181 18 [1,3,0,0,14,10,12,16,15,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175362⟩, step175363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165958 : Forces 17 181 18 [1,3,0,0,14,10,12,16,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143078 : Forces 17 181 17 [1,3,0,0,14,10,12,16,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165955⟩, step165956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165957⟩, True.intro⟩, step165958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143079 : Forces 17 181 17 [1,3,0,0,14,10,12,0,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step143080 : Forces 17 181 17 [1,3,0,0,14,10,12,0,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113025 : Forces 17 181 16 [1,3,0,0,14,10,12,0,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143076⟩, step143077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143078⟩, True.intro⟩, True.intro⟩, step143079⟩, True.intro⟩, step143080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113026 : Forces 17 181 16 [1,3,0,0,14,10,12,0,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step113027 : Forces 17 181 16 [1,3,0,0,14,10,12,0,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step90061 : Forces 17 181 15 [1,3,0,0,14,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113022⟩, step113023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113024⟩, step113025⟩, True.intro⟩, step113026⟩, True.intro⟩, step113027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113028 : Forces 17 181 16 [1,3,0,0,0,10,12,14,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step113029 : Forces 17 181 16 [1,3,15,0,0,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step143081 : Forces 17 181 17 [1,3,0,15,0,10,12,14,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143082 : Forces 17 181 17 [1,3,16,15,0,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step143083 : Forces 17 181 17 [1,3,0,15,16,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step165959 : Forces 17 181 18 [1,3,0,15,0,10,12,14,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165960 : Forces 17 181 18 [1,3,17,15,0,10,12,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step165961 : Forces 17 181 18 [1,3,0,15,17,10,12,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step165962 : Forces 17 181 18 [1,3,0,15,0,10,12,14,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165963 : Forces 17 181 18 [1,3,0,15,0,10,12,14,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step143084 : Forces 17 181 17 [1,3,0,15,0,10,12,14,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165960⟩, True.intro⟩, step165961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165962⟩, True.intro⟩, step165963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165964 : Forces 17 181 18 [1,3,0,15,0,10,12,14,0,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165965 : Forces 17 181 18 [1,3,17,15,0,10,12,14,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step165966 : Forces 17 181 18 [1,3,0,15,17,10,12,14,0,8,16,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step165967 : Forces 17 181 18 [1,3,0,15,0,10,12,14,17,8,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step165968 : Forces 17 181 18 [1,3,0,15,0,10,12,14,0,8,16,9,17,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step143085 : Forces 17 181 17 [1,3,0,15,0,10,12,14,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165965⟩, True.intro⟩, step165966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143086 : Forces 17 181 17 [1,3,0,15,0,10,12,14,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113030 : Forces 17 181 16 [1,3,0,15,0,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143082⟩, True.intro⟩, step143083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143084⟩, True.intro⟩, step143085⟩, True.intro⟩, step143086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143087 : Forces 17 181 17 [1,3,0,0,15,10,12,14,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143088 : Forces 17 181 17 [1,3,16,0,15,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(208,p 0x8506b109cb5192d2814938a49878c41862083102),(834,p 0x42835864c5a8b94940949c68841842082102),(416,p 0xd6b4c96b50a4a42108),(1875,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step165969 : Forces 17 181 18 [1,3,0,16,15,10,12,14,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165970 : Forces 17 181 18 [1,3,17,16,15,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step165971 : Forces 17 181 18 [1,3,0,16,15,10,12,14,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step165972 : Forces 17 181 18 [1,3,0,16,15,10,12,14,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165973 : Forces 17 181 18 [1,3,0,16,15,10,12,14,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 37 ?_
  decide +kernel

theorem step143089 : Forces 17 181 17 [1,3,0,16,15,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165971⟩, True.intro⟩, step165972⟩, True.intro⟩, step165973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165974 : Forces 17 181 18 [1,3,0,0,15,10,12,14,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175365 : Forces 17 181 19 [1,3,17,0,15,10,12,14,16,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175366 : Forces 17 181 19 [1,3,17,18,15,10,12,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 38 ?_
  decide +kernel

theorem step175367 : Forces 17 181 19 [1,3,17,0,15,10,12,14,16,8,18,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step175368 : Forces 17 181 19 [1,3,17,0,15,10,12,14,16,8,0,9,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step165975 : Forces 17 181 18 [1,3,17,0,15,10,12,14,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175367⟩, True.intro⟩, step175368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165976 : Forces 17 181 18 [1,3,0,17,15,10,12,14,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step165977 : Forces 17 181 18 [1,3,0,0,15,10,12,14,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165978 : Forces 17 181 18 [1,3,0,0,15,10,12,14,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step143090 : Forces 17 181 17 [1,3,0,0,15,10,12,14,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165975⟩, step165976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165977⟩, True.intro⟩, step165978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143091 : Forces 17 181 17 [1,3,0,0,15,10,12,14,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step143092 : Forces 17 181 17 [1,3,0,0,15,10,12,14,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step113031 : Forces 17 181 16 [1,3,0,0,15,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143088⟩, step143089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143090⟩, True.intro⟩, step143091⟩, True.intro⟩, step143092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143093 : Forces 17 181 17 [1,3,0,0,0,10,12,14,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step143094 : Forces 17 181 17 [1,3,16,0,0,10,12,14,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x213dac3262d42d691e68841842082102),(667,p 0x1ad6992d6a1a2108),(1333,p 0x2d6b162108)] ?_
  decide +kernel

theorem step165979 : Forces 17 181 18 [1,3,0,16,0,10,12,14,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165980 : Forces 17 181 18 [1,3,17,16,0,10,12,14,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step175369 : Forces 17 181 19 [1,3,0,16,17,10,12,14,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175370 : Forces 17 181 19 [1,3,18,16,17,10,12,14,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 37 ?_
  decide +kernel

theorem step175371 : Forces 17 181 19 [1,3,0,16,17,10,12,14,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step175372 : Forces 17 181 19 [1,3,0,16,17,10,12,14,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step165981 : Forces 17 181 18 [1,3,0,16,17,10,12,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175371⟩, True.intro⟩, step175372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165982 : Forces 17 181 18 [1,3,0,16,0,10,12,14,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step165983 : Forces 17 181 18 [1,3,0,16,0,10,12,14,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143095 : Forces 17 181 17 [1,3,0,16,0,10,12,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165980⟩, True.intro⟩, step165981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165982⟩, True.intro⟩, step165983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143096 : Forces 17 181 17 [1,3,0,0,16,10,12,14,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step165984 : Forces 17 181 18 [1,3,0,0,0,10,12,14,15,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b544cf34618830c2),(4,p 0x10a0d6106ac6b5444f34618830c2),(12,p 0x10a0d60e6ac6b5444f34518828c2),(8,p 0x426b583cb24418820c2),(4,p 0x6b5a3491c318818c2),(2,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step165985 : Forces 17 181 18 [1,3,17,0,0,10,12,14,15,8,16,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad162108)] ?_
  decide +kernel

theorem step175373 : Forces 17 181 19 [1,3,0,17,0,10,12,14,15,8,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175374 : Forces 17 181 19 [1,3,18,17,0,10,12,14,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 39 ?_
  decide +kernel

theorem step175375 : Forces 17 181 19 [1,3,0,17,18,10,12,14,15,8,16,9,0,6,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141ac20d5906a86b5234618830c2)] ?_
  decide +kernel

theorem step175376 : Forces 17 181 19 [1,3,0,17,0,10,12,14,15,8,16,9,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step165986 : Forces 17 181 18 [1,3,0,17,0,10,12,14,15,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175374⟩, True.intro⟩, step175375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165987 : Forces 17 181 18 [1,3,0,0,17,10,12,14,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step165988 : Forces 17 181 18 [1,3,0,0,0,10,12,14,15,8,16,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143097 : Forces 17 181 17 [1,3,0,0,0,10,12,14,15,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165985⟩, step165986⟩, step165987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143098 : Forces 17 181 17 [1,3,0,0,0,10,12,14,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113032 : Forces 17 181 16 [1,3,0,0,0,10,12,14,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143094⟩, step143095⟩, step143096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143097⟩, True.intro⟩, step143098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113033 : Forces 17 181 16 [1,3,0,0,0,10,12,14,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8c98940b49c524c45134618830c2),(588,p 0xd6b452522c91c318818c2),(1177,p 0x94a459218c6)] ?_
  decide +kernel

theorem step113034 : Forces 17 181 16 [1,3,0,0,0,10,12,14,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90062 : Forces 17 181 15 [1,3,0,0,0,10,12,14,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113029⟩, step113030⟩, step113031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113032⟩, True.intro⟩, step113033⟩, True.intro⟩, step113034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90063 : Forces 17 181 15 [1,3,0,0,0,10,12,0,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step90064 : Forces 17 181 15 [1,3,0,0,0,10,12,0,0,8,14,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step90065 : Forces 17 181 15 [1,3,0,0,0,10,12,0,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71636 : Forces 17 181 14 [1,3,0,0,0,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90059⟩, step90060⟩, step90061⟩, True.intro⟩, True.intro⟩, step90062⟩, step90063⟩, True.intro⟩, step90064⟩, True.intro⟩, step90065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53463 : Forces 17 181 13 [1,3,0,0,0,10,12,0,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71636
  decide +kernel

end Pure17L181
