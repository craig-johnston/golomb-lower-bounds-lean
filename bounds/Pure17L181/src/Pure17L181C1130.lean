import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90986 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,9,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step90987 : Forces 17 181 15 [1,3,14,0,0,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step114925 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step114926 : Forces 17 181 16 [1,3,15,14,0,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step114927 : Forces 17 181 16 [1,3,0,14,15,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(278,p 0x2141ac4282d46592d0714830941442083c718838c2),(555,p 0x10a0d61d316a32a948389418420a2c518828c2),(834,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step145823 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145824 : Forces 17 181 17 [1,3,16,14,0,12,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(714,p 0x10a0d619316a2e525025271e3148),(715,p 0x84e6b0c98b51525281a2948),(3571,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step168055 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step168056 : Forces 17 181 18 [1,3,17,14,16,12,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d45ca4a04a4e),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step168057 : Forces 17 181 18 [1,3,0,14,16,12,10,15,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step168058 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step168059 : Forces 17 181 18 [1,3,0,14,16,12,10,15,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145825 : Forces 17 181 17 [1,3,0,14,16,12,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168057⟩, True.intro⟩, step168058⟩, True.intro⟩, step168059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145826 : Forces 17 181 17 [1,3,0,14,0,12,10,15,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145827 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step145828 : Forces 17 181 17 [1,3,0,14,0,12,10,15,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114928 : Forces 17 181 16 [1,3,0,14,0,12,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145824⟩, True.intro⟩, step145825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145826⟩, True.intro⟩, step145827⟩, True.intro⟩, step145828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145829 : Forces 17 181 17 [1,3,0,14,0,12,10,0,15,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145830 : Forces 17 181 17 [1,3,16,14,0,12,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d692a4a0e21061e3148),(2,p 0x16b588420294a)] ?_
  decide +kernel

theorem step168060 : Forces 17 181 18 [1,3,0,14,16,12,10,0,15,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step168061 : Forces 17 181 18 [1,3,17,14,16,12,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d254a41c420c),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step168062 : Forces 17 181 18 [1,3,0,14,16,12,10,17,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step176127 : Forces 17 181 19 [1,3,0,14,16,12,10,0,15,9,17,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step176128 : Forces 17 181 19 [1,3,18,14,16,12,10,0,15,9,17,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step176129 : Forces 17 181 19 [1,3,0,14,16,12,10,18,15,9,17,8,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step176130 : Forces 17 181 19 [1,3,0,14,16,12,10,0,15,9,17,8,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step168063 : Forces 17 181 18 [1,3,0,14,16,12,10,0,15,9,17,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168064 : Forces 17 181 18 [1,3,0,14,16,12,10,0,15,9,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145831 : Forces 17 181 17 [1,3,0,14,16,12,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168062⟩, True.intro⟩, True.intro⟩, step168063⟩, True.intro⟩, step168064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145832 : Forces 17 181 17 [1,3,0,14,0,12,10,16,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145833 : Forces 17 181 17 [1,3,0,14,0,12,10,0,15,9,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145834 : Forces 17 181 17 [1,3,0,14,0,12,10,0,15,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114929 : Forces 17 181 16 [1,3,0,14,0,12,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145830⟩, True.intro⟩, step145831⟩, True.intro⟩, True.intro⟩, step145832⟩, True.intro⟩, True.intro⟩, step145833⟩, True.intro⟩, step145834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145835 : Forces 17 181 17 [1,3,0,14,0,12,10,0,0,9,15,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step145836 : Forces 17 181 17 [1,3,16,14,0,12,10,0,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step145837 : Forces 17 181 17 [1,3,0,14,16,12,10,0,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step168065 : Forces 17 181 18 [1,3,0,14,0,12,10,16,0,9,15,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step176131 : Forces 17 181 19 [1,3,17,14,0,12,10,16,0,9,15,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step176132 : Forces 17 181 19 [1,3,17,14,18,12,10,16,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 32 ?_
  decide +kernel

theorem step176133 : Forces 17 181 19 [1,3,17,14,0,12,10,16,18,9,15,8,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 34 ?_
  decide +kernel

theorem step176134 : Forces 17 181 19 [1,3,17,14,0,12,10,16,0,9,15,8,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step168066 : Forces 17 181 18 [1,3,17,14,0,12,10,16,0,9,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168067 : Forces 17 181 18 [1,3,0,14,17,12,10,16,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step168068 : Forces 17 181 18 [1,3,0,14,0,12,10,16,17,9,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step168069 : Forces 17 181 18 [1,3,0,14,0,12,10,16,0,9,15,8,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145838 : Forces 17 181 17 [1,3,0,14,0,12,10,16,0,9,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168066⟩, True.intro⟩, step168067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168070 : Forces 17 181 18 [1,3,0,14,0,12,10,0,16,9,15,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step168071 : Forces 17 181 18 [1,3,17,14,0,12,10,0,16,9,15,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step168072 : Forces 17 181 18 [1,3,0,14,17,12,10,0,16,9,15,8,0,6,5,2] [] Required := by
  refine priced 17 [(1,p 0x8506b0835641aa1ad499310714830941442083c718838c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step168073 : Forces 17 181 18 [1,3,0,14,0,12,10,17,16,9,15,8,0,6,5,2] [] Required := by
  refine priced 10001 [(417,p 0x8506b083563daa22394834618830c2),(416,p 0x42835835ab1e314824418820c2),(2500,p 0x529418c6)] ?_
  decide +kernel

theorem step168074 : Forces 17 181 18 [1,3,0,14,0,12,10,0,16,9,15,8,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step145839 : Forces 17 181 17 [1,3,0,14,0,12,10,0,16,9,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168071⟩, True.intro⟩, step168072⟩, True.intro⟩, True.intro⟩, step168073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145840 : Forces 17 181 17 [1,3,0,14,0,12,10,0,0,9,15,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114930 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,9,15,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145836⟩, True.intro⟩, step145837⟩, True.intro⟩, True.intro⟩, step145838⟩, step145839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114931 : Forces 17 181 16 [1,3,0,14,0,12,10,0,0,9,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step90988 : Forces 17 181 15 [1,3,0,14,0,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114926⟩, True.intro⟩, step114927⟩, True.intro⟩, True.intro⟩, step114928⟩, step114929⟩, True.intro⟩, step114930⟩, True.intro⟩, step114931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114932 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step114933 : Forces 17 181 16 [1,3,15,0,14,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step114934 : Forces 17 181 16 [1,3,0,15,14,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(278,p 0x2141ac4282d46592d0714830941442083c718838c2),(555,p 0x10a0d61d316a32a948389418420a2c518828c2),(834,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step145841 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145842 : Forces 17 181 17 [1,3,16,0,14,12,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b94940949c68841842082102),(3,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145843 : Forces 17 181 17 [1,3,0,16,14,12,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(339,p 0x8506b10a0b519312816938a4984a4a3c718838c2),(508,p 0x4283586cc5a8c94940a49c4a4c2c518828c2),(339,p 0x16b5894a418c6),(339,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step145844 : Forces 17 181 17 [1,3,0,0,14,12,10,15,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step145845 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step145846 : Forces 17 181 17 [1,3,0,0,14,12,10,15,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114935 : Forces 17 181 16 [1,3,0,0,14,12,10,15,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145842⟩, step145843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145844⟩, True.intro⟩, step145845⟩, True.intro⟩, step145846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145847 : Forces 17 181 17 [1,3,0,0,14,12,10,0,15,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145848 : Forces 17 181 17 [1,3,16,0,14,12,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x8506b0c98b50b5a4a92838841868841842082102),(589,p 0xd6b4c96b5084202108),(2353,p 0x16b5884202108)] ?_
  decide +kernel

theorem step145849 : Forces 17 181 17 [1,3,0,16,14,12,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10a0d621416a1ab4992d0714830941442083c718838c2),(638,p 0x8506b0e98b50c5a4a948389418420a2c518828c2),(1064,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step145850 : Forces 17 181 17 [1,3,0,0,14,12,10,16,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step145851 : Forces 17 181 17 [1,3,0,0,14,12,10,0,15,9,16,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step145852 : Forces 17 181 17 [1,3,0,0,14,12,10,0,15,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114936 : Forces 17 181 16 [1,3,0,0,14,12,10,0,15,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145848⟩, step145849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145850⟩, True.intro⟩, True.intro⟩, step145851⟩, True.intro⟩, step145852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114937 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,9,15,8,0,6,5,2] [] Required := by
  refine priced 10007 [(185,p 0x2141ac20d5906a8db2620e2d061482913c718838c2),(371,p 0x2141ac20d5906a8db25a0e29061282913c718838c2),(555,p 0x35ad2a89083891c318818c2)] ?_
  decide +kernel

theorem step114938 : Forces 17 181 16 [1,3,0,0,14,12,10,0,0,9,0,8,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90989 : Forces 17 181 15 [1,3,0,0,14,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114933⟩, step114934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114935⟩, step114936⟩, True.intro⟩, step114937⟩, True.intro⟩, step114938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114939 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114940 : Forces 17 181 16 [1,3,15,0,0,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145853 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145854 : Forces 17 181 17 [1,3,16,15,0,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(714,p 0x10a0d619316a2e525025271e3148),(715,p 0x84e6b0c98b51525281a2948),(3571,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step168075 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step168076 : Forces 17 181 18 [1,3,17,15,16,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step168077 : Forces 17 181 18 [1,3,0,15,16,12,10,14,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step176135 : Forces 17 181 19 [1,3,0,15,16,12,10,14,0,9,17,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step176136 : Forces 17 181 19 [1,3,18,15,16,12,10,14,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step176137 : Forces 17 181 19 [1,3,0,15,16,12,10,14,18,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step176138 : Forces 17 181 19 [1,3,0,15,16,12,10,14,0,9,17,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step168078 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,9,17,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168079 : Forces 17 181 18 [1,3,0,15,16,12,10,14,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step145855 : Forces 17 181 17 [1,3,0,15,16,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168077⟩, True.intro⟩, step168078⟩, True.intro⟩, step168079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145856 : Forces 17 181 17 [1,3,0,15,0,12,10,14,16,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145857 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145858 : Forces 17 181 17 [1,3,0,15,0,12,10,14,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114941 : Forces 17 181 16 [1,3,0,15,0,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145854⟩, True.intro⟩, step145855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145856⟩, True.intro⟩, step145857⟩, True.intro⟩, step145858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145859 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145860 : Forces 17 181 17 [1,3,16,0,15,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b94940949c68841842082102),(3,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step168080 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step168081 : Forces 17 181 18 [1,3,17,16,15,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step168082 : Forces 17 181 18 [1,3,0,16,15,12,10,14,17,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step176139 : Forces 17 181 19 [1,3,0,16,15,12,10,14,0,9,17,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step176140 : Forces 17 181 19 [1,3,18,16,15,12,10,14,0,9,17,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step176141 : Forces 17 181 19 [1,3,0,16,15,12,10,14,18,9,17,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step176142 : Forces 17 181 19 [1,3,0,16,15,12,10,14,0,9,17,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step168083 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,9,17,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168084 : Forces 17 181 18 [1,3,0,16,15,12,10,14,0,9,0,8,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step145861 : Forces 17 181 17 [1,3,0,16,15,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168082⟩, True.intro⟩, step168083⟩, True.intro⟩, step168084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168085 : Forces 17 181 18 [1,3,0,0,15,12,10,14,16,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176143 : Forces 17 181 19 [1,3,17,0,15,12,10,14,16,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176144 : Forces 17 181 19 [1,3,17,18,15,12,10,14,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step176145 : Forces 17 181 19 [1,3,17,0,15,12,10,14,16,9,18,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step176146 : Forces 17 181 19 [1,3,17,0,15,12,10,14,16,9,0,8,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step168086 : Forces 17 181 18 [1,3,17,0,15,12,10,14,16,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176145⟩, True.intro⟩, step176146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176147 : Forces 17 181 19 [1,3,0,17,15,12,10,14,16,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step176148 : Forces 17 181 19 [1,3,18,17,15,12,10,14,16,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step176149 : Forces 17 181 19 [1,3,0,17,15,12,10,14,16,9,18,8,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step176150 : Forces 17 181 19 [1,3,0,17,15,12,10,14,16,9,0,8,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step168087 : Forces 17 181 18 [1,3,0,17,15,12,10,14,16,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176149⟩, True.intro⟩, step176150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168088 : Forces 17 181 18 [1,3,0,0,15,12,10,14,16,9,17,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step168089 : Forces 17 181 18 [1,3,0,0,15,12,10,14,16,9,0,8,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step145862 : Forces 17 181 17 [1,3,0,0,15,12,10,14,16,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168086⟩, step168087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168088⟩, True.intro⟩, step168089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145863 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,9,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145864 : Forces 17 181 17 [1,3,0,0,15,12,10,14,0,9,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114942 : Forces 17 181 16 [1,3,0,0,15,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145860⟩, step145861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145862⟩, True.intro⟩, step145863⟩, True.intro⟩, step145864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114943 : Forces 17 181 16 [1,3,0,0,0,12,10,14,15,9,0,8,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114944 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,9,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step114945 : Forces 17 181 16 [1,3,0,0,0,12,10,14,0,9,0,8,15,6,5,2] [] Required := by
  refine collision 5 8 11 16 36 ?_
  decide +kernel

theorem step90990 : Forces 17 181 15 [1,3,0,0,0,12,10,14,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114940⟩, step114941⟩, step114942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114943⟩, True.intro⟩, step114944⟩, True.intro⟩, step114945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114946 : Forces 17 181 16 [1,3,0,0,0,12,10,0,14,9,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114947 : Forces 17 181 16 [1,3,15,0,0,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step145865 : Forces 17 181 17 [1,3,0,15,0,12,10,0,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step145866 : Forces 17 181 17 [1,3,16,15,0,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d692a4a0e21061e3148),(2,p 0x16b588420294a)] ?_
  decide +kernel

theorem step168090 : Forces 17 181 18 [1,3,0,15,16,12,10,0,14,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step168091 : Forces 17 181 18 [1,3,17,15,16,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d254a41c420c),(2,p 0xb5ac4210)] ?_
  decide +kernel

theorem step168092 : Forces 17 181 18 [1,3,0,15,16,12,10,17,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step176151 : Forces 17 181 19 [1,3,0,15,16,12,10,0,14,9,17,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step176152 : Forces 17 181 19 [1,3,18,15,16,12,10,0,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step176153 : Forces 17 181 19 [1,3,0,15,16,12,10,18,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 40 ?_
  decide +kernel

theorem step176154 : Forces 17 181 19 [1,3,0,15,16,12,10,0,14,9,17,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step168093 : Forces 17 181 18 [1,3,0,15,16,12,10,0,14,9,17,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168094 : Forces 17 181 18 [1,3,0,15,16,12,10,0,14,9,0,8,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step145867 : Forces 17 181 17 [1,3,0,15,16,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168092⟩, True.intro⟩, True.intro⟩, step168093⟩, True.intro⟩, step168094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145868 : Forces 17 181 17 [1,3,0,15,0,12,10,16,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step168095 : Forces 17 181 18 [1,3,0,15,0,12,10,0,14,9,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step168096 : Forces 17 181 18 [1,3,17,15,0,12,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step168097 : Forces 17 181 18 [1,3,0,15,17,12,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step168098 : Forces 17 181 18 [1,3,0,15,0,12,10,17,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step168099 : Forces 17 181 18 [1,3,0,15,0,12,10,0,14,9,16,8,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145869 : Forces 17 181 17 [1,3,0,15,0,12,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168096⟩, True.intro⟩, step168097⟩, True.intro⟩, True.intro⟩, step168098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145870 : Forces 17 181 17 [1,3,0,15,0,12,10,0,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step114948 : Forces 17 181 16 [1,3,0,15,0,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145866⟩, True.intro⟩, step145867⟩, True.intro⟩, True.intro⟩, step145868⟩, True.intro⟩, True.intro⟩, step145869⟩, True.intro⟩, step145870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145871 : Forces 17 181 17 [1,3,0,0,15,12,10,0,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145872 : Forces 17 181 17 [1,3,16,0,15,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step168100 : Forces 17 181 18 [1,3,0,16,15,12,10,0,14,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step168101 : Forces 17 181 18 [1,3,17,16,15,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step168102 : Forces 17 181 18 [1,3,0,16,15,12,10,17,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step176155 : Forces 17 181 19 [1,3,0,16,15,12,10,0,14,9,17,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step176156 : Forces 17 181 19 [1,3,18,16,15,12,10,0,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step176157 : Forces 17 181 19 [1,3,0,16,15,12,10,18,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 40 ?_
  decide +kernel

theorem step176158 : Forces 17 181 19 [1,3,0,16,15,12,10,0,14,9,17,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step168103 : Forces 17 181 18 [1,3,0,16,15,12,10,0,14,9,17,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168104 : Forces 17 181 18 [1,3,0,16,15,12,10,0,14,9,0,8,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145873 : Forces 17 181 17 [1,3,0,16,15,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168102⟩, True.intro⟩, True.intro⟩, step168103⟩, True.intro⟩, step168104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168105 : Forces 17 181 18 [1,3,0,0,15,12,10,16,14,9,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step176159 : Forces 17 181 19 [1,3,17,0,15,12,10,16,14,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step176160 : Forces 17 181 19 [1,3,17,18,15,12,10,16,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step176161 : Forces 17 181 19 [1,3,17,0,15,12,10,16,14,9,18,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step176162 : Forces 17 181 19 [1,3,17,0,15,12,10,16,14,9,0,8,18,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step168106 : Forces 17 181 18 [1,3,17,0,15,12,10,16,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176161⟩, True.intro⟩, step176162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176163 : Forces 17 181 19 [1,3,0,17,15,12,10,16,14,9,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step176164 : Forces 17 181 19 [1,3,18,17,15,12,10,16,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 39 ?_
  decide +kernel

theorem step176165 : Forces 17 181 19 [1,3,0,17,15,12,10,16,14,9,18,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step176166 : Forces 17 181 19 [1,3,0,17,15,12,10,16,14,9,0,8,18,6,5,2] [] Required := by
  refine collision 7 10 11 16 39 ?_
  decide +kernel

theorem step168107 : Forces 17 181 18 [1,3,0,17,15,12,10,16,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176165⟩, True.intro⟩, step176166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168108 : Forces 17 181 18 [1,3,0,0,15,12,10,16,14,9,17,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step168109 : Forces 17 181 18 [1,3,0,0,15,12,10,16,14,9,0,8,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step145874 : Forces 17 181 17 [1,3,0,0,15,12,10,16,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168106⟩, step168107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168108⟩, True.intro⟩, step168109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168110 : Forces 17 181 18 [1,3,0,0,15,12,10,0,14,9,16,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step168111 : Forces 17 181 18 [1,3,17,0,15,12,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step176167 : Forces 17 181 19 [1,3,0,17,15,12,10,0,14,9,16,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step176168 : Forces 17 181 19 [1,3,18,17,15,12,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 39 ?_
  decide +kernel

theorem step176169 : Forces 17 181 19 [1,3,0,17,15,12,10,18,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 32 ?_
  decide +kernel

theorem step176170 : Forces 17 181 19 [1,3,0,17,15,12,10,0,14,9,16,8,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step168112 : Forces 17 181 18 [1,3,0,17,15,12,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168113 : Forces 17 181 18 [1,3,0,0,15,12,10,17,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step168114 : Forces 17 181 18 [1,3,0,0,15,12,10,0,14,9,16,8,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step145875 : Forces 17 181 17 [1,3,0,0,15,12,10,0,14,9,16,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step168110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168111⟩, step168112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145876 : Forces 17 181 17 [1,3,0,0,15,12,10,0,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114949 : Forces 17 181 16 [1,3,0,0,15,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145872⟩, step145873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145874⟩, True.intro⟩, True.intro⟩, step145875⟩, True.intro⟩, step145876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145877 : Forces 17 181 17 [1,3,0,0,0,12,10,15,14,9,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step145878 : Forces 17 181 17 [1,3,16,0,0,12,10,15,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3262d42d691e68841842082102),(1,p 0x6b5a316b1a2108),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step145879 : Forces 17 181 17 [1,3,0,16,0,12,10,15,14,9,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step145880 : Forces 17 181 17 [1,3,0,0,16,12,10,15,14,9,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step145881 : Forces 17 181 17 [1,3,0,0,0,12,10,15,14,9,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step145882 : Forces 17 181 17 [1,3,0,0,0,12,10,15,14,9,0,8,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step114950 : Forces 17 181 16 [1,3,0,0,0,12,10,15,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145878⟩, step145879⟩, step145880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145881⟩, True.intro⟩, step145882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114951 : Forces 17 181 16 [1,3,0,0,0,12,10,0,14,9,15,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step114952 : Forces 17 181 16 [1,3,0,0,0,12,10,0,14,9,0,8,15,6,5,2] [] Required := by
  refine collision 8 10 11 13 23 ?_
  decide +kernel

theorem step90991 : Forces 17 181 15 [1,3,0,0,0,12,10,0,14,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114947⟩, step114948⟩, step114949⟩, True.intro⟩, True.intro⟩, step114950⟩, True.intro⟩, True.intro⟩, step114951⟩, True.intro⟩, step114952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90992 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,9,14,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step90993 : Forces 17 181 15 [1,3,0,0,0,12,10,0,0,9,0,8,14,6,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step71752 : Forces 17 181 14 [1,3,0,0,0,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90987⟩, step90988⟩, step90989⟩, True.intro⟩, True.intro⟩, step90990⟩, step90991⟩, True.intro⟩, step90992⟩, True.intro⟩, step90993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53859 : Forces 17 181 13 [1,3,0,0,0,12,10,0,0,9,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71752
  decide +kernel

end Pure17L181
