import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89618 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step89619 : Forces 17 181 15 [1,3,14,10,0,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step89620 : Forces 17 181 15 [1,3,0,10,14,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8caa520e44831439882c518828c2),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step112027 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step112028 : Forces 17 181 16 [1,3,15,10,0,14,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step112029 : Forces 17 181 16 [1,3,0,10,15,14,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(351,p 0x2141ac4282d46592d0714830941442083c718838c2),(175,p 0x10a0d61b316a32b948389418420a2c518828c2),(351,p 0x8506b0c98b51954a41c420c2c518828c2),(527,p 0x2d6b264210)] ?_
  decide +kernel

theorem step141641 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step141642 : Forces 17 181 17 [1,3,16,10,0,14,9,15,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x109cd619316a2e525025271e3148)] ?_
  decide +kernel

theorem step141643 : Forces 17 181 17 [1,3,0,10,16,14,9,15,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141644 : Forces 17 181 17 [1,3,0,10,0,14,9,15,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141645 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step141646 : Forces 17 181 17 [1,3,0,10,0,14,9,15,0,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step112030 : Forces 17 181 16 [1,3,0,10,0,14,9,15,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141642⟩, True.intro⟩, step141643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141644⟩, True.intro⟩, step141645⟩, True.intro⟩, step141646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112031 : Forces 17 181 16 [1,3,0,10,0,14,9,0,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112032 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step112033 : Forces 17 181 16 [1,3,0,10,0,14,9,0,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step89621 : Forces 17 181 15 [1,3,0,10,0,14,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112028⟩, True.intro⟩, step112029⟩, True.intro⟩, True.intro⟩, step112030⟩, step112031⟩, True.intro⟩, step112032⟩, True.intro⟩, step112033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112034 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step112035 : Forces 17 181 16 [1,3,15,10,0,0,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step112036 : Forces 17 181 16 [1,3,0,10,15,0,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step112037 : Forces 17 181 16 [1,3,0,10,0,15,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(417,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(416,p 0x10a0d61b316a32525029271e39482c518828c2),(417,p 0x109cd619316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step112038 : Forces 17 181 16 [1,3,0,10,0,0,9,14,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112039 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112040 : Forces 17 181 16 [1,3,0,10,0,0,9,14,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step89622 : Forces 17 181 15 [1,3,0,10,0,0,9,14,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112035⟩, True.intro⟩, step112036⟩, step112037⟩, True.intro⟩, True.intro⟩, step112038⟩, True.intro⟩, step112039⟩, True.intro⟩, step112040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89623 : Forces 17 181 15 [1,3,0,10,0,0,9,0,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step112041 : Forces 17 181 16 [1,3,0,10,0,0,9,0,0,8,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step112042 : Forces 17 181 16 [1,3,15,10,0,0,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step112043 : Forces 17 181 16 [1,3,0,10,15,0,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 10002 [(278,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(555,p 0x10a0d60d6accae520e44731439882c518828c2),(93,p 0x84e6b0baa4a0e44731431882c518828c2),(555,p 0x4c8420318c)] ?_
  decide +kernel

theorem step141647 : Forces 17 181 17 [1,3,0,10,0,15,9,0,0,8,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step141648 : Forces 17 181 17 [1,3,16,10,0,15,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step141649 : Forces 17 181 17 [1,3,0,10,16,15,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164909 : Forces 17 181 18 [1,3,0,10,0,15,9,16,0,8,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164910 : Forces 17 181 18 [1,3,17,10,0,15,9,16,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x735a2929162948)] ?_
  decide +kernel

theorem step174839 : Forces 17 181 19 [1,3,0,10,17,15,9,16,0,8,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174840 : Forces 17 181 19 [1,3,18,10,17,15,9,16,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step174841 : Forces 17 181 19 [1,3,0,10,17,15,9,16,18,8,14,12,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174842 : Forces 17 181 19 [1,3,0,10,17,15,9,16,0,8,14,12,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164911 : Forces 17 181 18 [1,3,0,10,17,15,9,16,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164912 : Forces 17 181 18 [1,3,0,10,0,15,9,16,17,8,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step164913 : Forces 17 181 18 [1,3,0,10,0,15,9,16,0,8,14,12,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 40 ?_
  decide +kernel

theorem step141650 : Forces 17 181 17 [1,3,0,10,0,15,9,16,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164910⟩, True.intro⟩, step164911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141651 : Forces 17 181 17 [1,3,0,10,0,15,9,0,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141652 : Forces 17 181 17 [1,3,0,10,0,15,9,0,0,8,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step112044 : Forces 17 181 16 [1,3,0,10,0,15,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141648⟩, True.intro⟩, step141649⟩, True.intro⟩, True.intro⟩, step141650⟩, step141651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141653 : Forces 17 181 17 [1,3,0,10,0,0,9,15,0,8,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step141654 : Forces 17 181 17 [1,3,16,10,0,0,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step141655 : Forces 17 181 17 [1,3,0,10,16,0,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step164914 : Forces 17 181 18 [1,3,0,10,0,16,9,15,0,8,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164915 : Forces 17 181 18 [1,3,17,10,0,16,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x735a2929162948)] ?_
  decide +kernel

theorem step174843 : Forces 17 181 19 [1,3,0,10,17,16,9,15,0,8,14,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step174844 : Forces 17 181 19 [1,3,18,10,17,16,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step174845 : Forces 17 181 19 [1,3,0,10,17,16,9,15,18,8,14,12,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step174846 : Forces 17 181 19 [1,3,0,10,17,16,9,15,0,8,14,12,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step164916 : Forces 17 181 18 [1,3,0,10,17,16,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164917 : Forces 17 181 18 [1,3,0,10,0,16,9,15,17,8,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step164918 : Forces 17 181 18 [1,3,0,10,0,16,9,15,0,8,14,12,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 40 ?_
  decide +kernel

theorem step141656 : Forces 17 181 17 [1,3,0,10,0,16,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164915⟩, True.intro⟩, step164916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141657 : Forces 17 181 17 [1,3,0,10,0,0,9,15,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141658 : Forces 17 181 17 [1,3,0,10,0,0,9,15,0,8,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step112045 : Forces 17 181 16 [1,3,0,10,0,0,9,15,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141654⟩, True.intro⟩, step141655⟩, step141656⟩, True.intro⟩, True.intro⟩, step141657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112046 : Forces 17 181 16 [1,3,0,10,0,0,9,0,15,8,14,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b565ca41c89e39482c518828c2)] ?_
  decide +kernel

theorem step112047 : Forces 17 181 16 [1,3,0,10,0,0,9,0,0,8,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89624 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112042⟩, True.intro⟩, step112043⟩, step112044⟩, True.intro⟩, step112045⟩, step112046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89625 : Forces 17 181 15 [1,3,0,10,0,0,9,0,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step71581 : Forces 17 181 14 [1,3,0,10,0,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89619⟩, True.intro⟩, step89620⟩, step89621⟩, True.intro⟩, step89622⟩, step89623⟩, True.intro⟩, step89624⟩, True.intro⟩, step89625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53286 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71581
  decide +kernel

theorem step53287 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 10000 [(126,p 0x430a0b51b5cb41caa239482c518828c2),(321,p 0x42e98b5175ca41c9a239482c518828c2),(46,p 0x42e98b51754a41c89e39482c518828c2),(45,p 0x42d98b51754a41c89e39482c518828c2),(367,p 0x42d98b51754941c89e314824418820c2),(137,p 0x36c98b51754941c89e294824418820c2),(711,p 0x32b96b51544841c79a29481c318818c2),(194,p 0xb96b51521081a294a)] ?_
  decide +kernel

theorem step53288 : Forces 17 181 13 [1,3,0,0,10,0,9,0,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41ca92628f34618830c2),(4,p 0x10c309ab5195cb41ca90628f34618830c2),(12,p 0x10c2e9ab5195ca41c990628f34518828c2),(8,p 0x10b6c98b51754941c88e628b24418820c2),(4,p 0xdb2c96b51544841c78c62891c318818c2),(2,p 0x36c96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step53289 : Forces 17 181 13 [1,3,12,0,10,0,9,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac99084063182108)] ?_
  decide +kernel

theorem step53290 : Forces 17 181 13 [1,3,0,12,10,0,9,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(206,p 0x8618505a8cb25a0e54931441883c718838c2),(344,p 0x8616cc5a8cae520e4c831439882c518828c2),(103,p 0x8616cc5a8cae520e44831439882c518828c2),(137,p 0x8616cc5a8cae520e44731439882c518828c2),(103,p 0x8616cc5a8bae520e44731439882c518828c2),(104,p 0x85b64c5a8baa4a0e44731431882c418820c2),(68,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step53291 : Forces 17 181 13 [1,3,0,0,10,12,9,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x8618505a8db25a0e29061482913c718838c2),(192,p 0x8616cc5a8caa520e250610828f2c518828c2),(64,p 0x216d92d6a2a990838b1c318818c2),(641,p 0x1d6572d6a2a890838b1c318818c2),(128,p 0x1b6572d6a2a89083891c318818c2),(385,p 0x318c264210)] ?_
  decide +kernel

theorem step89626 : Forces 17 181 15 [1,3,0,0,10,0,9,12,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89627 : Forces 17 181 15 [1,3,14,0,10,0,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1294863182108)] ?_
  decide +kernel

theorem step89628 : Forces 17 181 15 [1,3,0,14,10,0,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x430b662d464b4a0524e4c831439882c518828c2),(370,p 0x430b662d45ca4a0524e44831439882c518828c2),(370,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step112048 : Forces 17 181 16 [1,3,0,0,10,14,9,12,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step112049 : Forces 17 181 16 [1,3,15,0,10,14,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a42108)] ?_
  decide +kernel

theorem step112050 : Forces 17 181 16 [1,3,0,15,10,14,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10c309ab519312816938a4984a4a34618830c2),(1,p 0x430b262d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step112051 : Forces 17 181 16 [1,3,0,0,10,14,9,12,15,8,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step112052 : Forces 17 181 16 [1,3,0,0,10,14,9,12,0,8,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step141659 : Forces 17 181 17 [1,3,0,0,10,14,9,12,0,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141660 : Forces 17 181 17 [1,3,16,0,10,14,9,12,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step141661 : Forces 17 181 17 [1,3,0,16,10,14,9,12,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x8506b109eb519312816938a498524a3c718838c2),(1,p 0x2139ac3262d45ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step141662 : Forces 17 181 17 [1,3,0,0,10,14,9,12,16,8,0,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step141663 : Forces 17 181 17 [1,3,0,0,10,14,9,12,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141664 : Forces 17 181 17 [1,3,0,0,10,14,9,12,0,8,0,15,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d464c4a05a4e292612928f34618830c2),(51,p 0x21356a325a502d2714930f34618830c2),(100,p 0x1f316a325a502d2712930f34518828c2),(244,p 0x1d316a325a50292712930f34518828c2),(99,p 0x1d316a325a50292712930f2c518828c2),(300,p 0xc98b517292812938d24418820c2),(191,p 0x64b5a8a92940b24318818c2),(4,p 0x64b5a8a92940b1c318818c2),(4,p 0x192d6a14948b1c318818c2),(144,p 0x192d6a1494891c318818c2),(78,p 0x2d6b1294891c318818c2),(27,p 0x5ad625291218c6)] ?_
  decide +kernel

theorem step112053 : Forces 17 181 16 [1,3,0,0,10,14,9,12,0,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141660⟩, step141661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141662⟩, True.intro⟩, step141663⟩, True.intro⟩, step141664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112054 : Forces 17 181 16 [1,3,0,0,10,14,9,12,0,8,0,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89629 : Forces 17 181 15 [1,3,0,0,10,14,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112049⟩, step112050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112051⟩, True.intro⟩, step112052⟩, step112053⟩, step112054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89630 : Forces 17 181 15 [1,3,0,0,10,0,9,12,14,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(870,p 0x2185b316a18b48b5a0990628f2c518828c2),(144,p 0x10bac98b50b5a488e628b24418820c2),(145,p 0x10b6c96b50b5a478e628b1c318818c2),(290,p 0x7595cb5a878c62891c318818c2)] ?_
  decide +kernel

theorem step112055 : Forces 17 181 16 [1,3,0,0,10,0,9,12,0,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112056 : Forces 17 181 16 [1,3,15,0,10,0,9,12,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step112057 : Forces 17 181 16 [1,3,0,15,10,0,9,12,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2184d62c631464b4a0524e4c831439882c518828c2),(370,p 0x2184d62c63145ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141665 : Forces 17 181 17 [1,3,0,0,10,15,9,12,0,8,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step141666 : Forces 17 181 17 [1,3,16,0,10,15,9,12,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step141667 : Forces 17 181 17 [1,3,0,16,10,15,9,12,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c628b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step141668 : Forces 17 181 17 [1,3,0,0,10,15,9,12,16,8,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step164919 : Forces 17 181 18 [1,3,0,0,10,15,9,12,0,8,14,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step164920 : Forces 17 181 18 [1,3,17,0,10,15,9,12,0,8,14,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step164921 : Forces 17 181 18 [1,3,0,17,10,15,9,12,0,8,14,16,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d519312816938a498524a3c718838c2),(1,p 0xd6b452521c318818c2)] ?_
  decide +kernel

theorem step164922 : Forces 17 181 18 [1,3,0,0,10,15,9,12,17,8,14,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step164923 : Forces 17 181 18 [1,3,0,0,10,15,9,12,0,8,14,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step141669 : Forces 17 181 17 [1,3,0,0,10,15,9,12,0,8,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step164919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164920⟩, step164921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141670 : Forces 17 181 17 [1,3,0,0,10,15,9,12,0,8,14,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step112058 : Forces 17 181 16 [1,3,0,0,10,15,9,12,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141666⟩, step141667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141668⟩, True.intro⟩, True.intro⟩, step141669⟩, step141670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112059 : Forces 17 181 16 [1,3,0,0,10,0,9,12,15,8,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141671 : Forces 17 181 17 [1,3,0,0,10,0,9,12,0,8,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step141672 : Forces 17 181 17 [1,3,16,0,10,0,9,12,0,8,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step141673 : Forces 17 181 17 [1,3,0,16,10,0,9,12,0,8,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(370,p 0x8506b06b565ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141674 : Forces 17 181 17 [1,3,0,0,10,16,9,12,0,8,14,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step141675 : Forces 17 181 17 [1,3,0,0,10,0,9,12,16,8,14,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step141676 : Forces 17 181 17 [1,3,0,0,10,0,9,12,0,8,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112060 : Forces 17 181 16 [1,3,0,0,10,0,9,12,0,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141672⟩, step141673⟩, True.intro⟩, step141674⟩, True.intro⟩, True.intro⟩, step141675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112061 : Forces 17 181 16 [1,3,0,0,10,0,9,12,0,8,14,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89631 : Forces 17 181 15 [1,3,0,0,10,0,9,12,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112056⟩, step112057⟩, True.intro⟩, step112058⟩, True.intro⟩, True.intro⟩, step112059⟩, True.intro⟩, True.intro⟩, step112060⟩, step112061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112062 : Forces 17 181 16 [1,3,0,0,10,0,9,12,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112063 : Forces 17 181 16 [1,3,15,0,10,0,9,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step112064 : Forces 17 181 16 [1,3,0,15,10,0,9,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(1,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141677 : Forces 17 181 17 [1,3,0,0,10,15,9,12,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141678 : Forces 17 181 17 [1,3,16,0,10,15,9,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step141679 : Forces 17 181 17 [1,3,0,16,10,15,9,12,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x8506b109ab519312816938a4984a4a34618830c2),(1,p 0x2141ac3262d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step141680 : Forces 17 181 17 [1,3,0,0,10,15,9,12,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141681 : Forces 17 181 17 [1,3,0,0,10,15,9,12,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141682 : Forces 17 181 17 [1,3,0,0,10,15,9,12,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 5 8 11 14 36 ?_
  decide +kernel

theorem step112065 : Forces 17 181 16 [1,3,0,0,10,15,9,12,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141678⟩, step141679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141680⟩, True.intro⟩, step141681⟩, True.intro⟩, step141682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112066 : Forces 17 181 16 [1,3,0,0,10,0,9,12,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step141683 : Forces 17 181 17 [1,3,0,0,10,0,9,12,0,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step141684 : Forces 17 181 17 [1,3,16,0,10,0,9,12,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step141685 : Forces 17 181 17 [1,3,0,16,10,0,9,12,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(370,p 0x8506b06b565ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step141686 : Forces 17 181 17 [1,3,0,0,10,16,9,12,0,8,15,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step141687 : Forces 17 181 17 [1,3,0,0,10,0,9,12,16,8,15,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step141688 : Forces 17 181 17 [1,3,0,0,10,0,9,12,0,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112067 : Forces 17 181 16 [1,3,0,0,10,0,9,12,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141684⟩, step141685⟩, True.intro⟩, step141686⟩, True.intro⟩, True.intro⟩, step141687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112068 : Forces 17 181 16 [1,3,0,0,10,0,9,12,0,8,0,14,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89632 : Forces 17 181 15 [1,3,0,0,10,0,9,12,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112063⟩, step112064⟩, True.intro⟩, step112065⟩, True.intro⟩, True.intro⟩, step112066⟩, True.intro⟩, step112067⟩, True.intro⟩, step112068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89633 : Forces 17 181 15 [1,3,0,0,10,0,9,12,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a8c96940a49c990628f34518828c2),(1,p 0xcae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step71582 : Forces 17 181 14 [1,3,0,0,10,0,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89627⟩, step89628⟩, True.intro⟩, step89629⟩, True.intro⟩, True.intro⟩, step89630⟩, True.intro⟩, step89631⟩, step89632⟩, step89633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53292 : Forces 17 181 13 [1,3,0,0,10,0,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71582
  decide +kernel

end Pure17L181
