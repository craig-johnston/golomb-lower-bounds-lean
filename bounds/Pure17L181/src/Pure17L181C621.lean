import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82137 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,6,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step82138 : Forces 17 181 15 [1,3,8,14,0,0,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step102823 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step102824 : Forces 17 181 16 [1,3,8,15,14,0,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step130023 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step130024 : Forces 17 181 17 [1,3,8,16,14,15,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 38 ?_
  decide +kernel

theorem step130025 : Forces 17 181 17 [1,3,8,0,14,15,10,13,16,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step130026 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,6,16,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step130027 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,6,0,9,16,0,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step130028 : Forces 17 181 17 [1,3,8,0,14,15,10,13,0,6,0,9,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102825 : Forces 17 181 16 [1,3,8,0,14,15,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step130023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130025⟩, True.intro⟩, step130026⟩, True.intro⟩, step130027⟩, step130028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102826 : Forces 17 181 16 [1,3,8,0,14,0,10,13,15,6,0,9,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102827 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,6,15,9,0,0,5,2] [] Required := by
  refine priced 10000 [(241,p 0x430a0d6106ac83546cc4a0624e5ca31488e41872083902),(542,p 0x430a0d60d6ac6b5464b4a0524e44831468a41852082902),(181,p 0x85b35ac2a4a503c631458841842082102),(120,p 0x2135ad1494873182108),(603,p 0xe738318c)] ?_
  decide +kernel

theorem step102828 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,6,0,9,15,0,5,2] [] Required := by
  refine priced 10001 [(206,p 0x42839a41cc4282d46cc4a05a4e54a31488e41872083902),(413,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(309,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(412,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step102829 : Forces 17 181 16 [1,3,8,0,14,0,10,13,0,6,0,9,0,15,5,2] [] Required := by
  refine priced 10004 [(313,p 0x2141ac366ad464b4a0524e4c831468a41852082902),(625,p 0x2141ac366ad464b4a0524e44831468a41852082902),(312,p 0xd9ad619316a2a4a503c631458841842082102),(313,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step82139 : Forces 17 181 15 [1,3,8,0,14,0,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102824⟩, True.intro⟩, step102825⟩, True.intro⟩, True.intro⟩, step102826⟩, True.intro⟩, step102827⟩, True.intro⟩, step102828⟩, step102829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102830 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102831 : Forces 17 181 16 [1,3,8,15,0,14,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step130029 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step130030 : Forces 17 181 17 [1,3,8,16,15,14,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step130031 : Forces 17 181 17 [1,3,8,0,15,14,10,13,16,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step130032 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,6,16,9,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x218506b0835641aa366250312716930a49488e41872083902),(1,p 0x218506b0835641aa366250312714930949488e41872083902)] ?_
  decide +kernel

theorem step130033 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,6,0,9,16,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(370,p 0x85073483986cd5a8b94940a49c68a41852082902)] ?_
  decide +kernel

theorem step130034 : Forces 17 181 17 [1,3,8,0,15,14,10,13,0,6,0,9,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102832 : Forces 17 181 16 [1,3,8,0,15,14,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step130029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130031⟩, True.intro⟩, step130032⟩, True.intro⟩, step130033⟩, step130034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102833 : Forces 17 181 16 [1,3,8,0,0,14,10,13,15,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step102834 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,6,15,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step102835 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,6,0,9,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step130035 : Forces 17 181 17 [1,3,8,0,0,14,10,13,0,6,0,9,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130036 : Forces 17 181 17 [1,3,8,16,0,14,10,13,0,6,0,9,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step156555 : Forces 17 181 18 [1,3,8,0,16,14,10,13,0,6,0,9,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156556 : Forces 17 181 18 [1,3,8,17,16,14,10,13,0,6,0,9,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a8c96940a49c4a4c),(769,p 0xd9ad6192d6a2a4a50)] ?_
  decide +kernel

theorem step156557 : Forces 17 181 18 [1,3,8,0,16,14,10,13,17,6,0,9,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step156558 : Forces 17 181 18 [1,3,8,0,16,14,10,13,0,6,17,9,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step156559 : Forces 17 181 18 [1,3,8,0,16,14,10,13,0,6,0,9,17,15,5,2] [] Required := by
  refine collision 5 8 12 15 37 ?_
  decide +kernel

theorem step130037 : Forces 17 181 17 [1,3,8,0,16,14,10,13,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step156555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156557⟩, True.intro⟩, step156558⟩, True.intro⟩, step156559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130038 : Forces 17 181 17 [1,3,8,0,0,14,10,13,16,6,0,9,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step130039 : Forces 17 181 17 [1,3,8,0,0,14,10,13,0,6,16,9,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step130040 : Forces 17 181 17 [1,3,8,0,0,14,10,13,0,6,0,9,16,15,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b316a2e525025271e58a41842082102)] ?_
  decide +kernel

theorem step102836 : Forces 17 181 16 [1,3,8,0,0,14,10,13,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step130035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130036⟩, step130037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130038⟩, True.intro⟩, step130039⟩, True.intro⟩, step130040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82140 : Forces 17 181 15 [1,3,8,0,0,14,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102831⟩, step102832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102833⟩, True.intro⟩, step102834⟩, True.intro⟩, step102835⟩, step102836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82141 : Forces 17 181 15 [1,3,8,0,0,0,10,13,14,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82142 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,6,14,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step82143 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,6,0,9,14,0,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step102837 : Forces 17 181 16 [1,3,8,0,0,0,10,13,0,6,0,9,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa678c41862083102),(4,p 0x42835884d5a8c96940b49caa278c41862083102),(12,p 0x42835874d5a8c96940a49c9a278c41852082902),(8,p 0x426b5864c5a8b94940949c89e58841842082102),(4,p 0xd6b4c96b50a4a479a2108),(2,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step102838 : Forces 17 181 16 [1,3,8,15,0,0,10,13,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step102839 : Forces 17 181 16 [1,3,8,0,15,0,10,13,0,6,0,9,0,14,5,2] [] Required := by
  refine priced 10004 [(313,p 0x2141ac366ad464b4a0524e4c831468a41852082902),(625,p 0x2141ac366ad464b4a0524e44831468a41852082902),(312,p 0xd9ad619316a2a4a503c631458841842082102),(313,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step130041 : Forces 17 181 17 [1,3,8,0,0,15,10,13,0,6,0,9,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130042 : Forces 17 181 17 [1,3,8,16,0,15,10,13,0,6,0,9,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step156560 : Forces 17 181 18 [1,3,8,0,16,15,10,13,0,6,0,9,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156561 : Forces 17 181 18 [1,3,8,17,16,15,10,13,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156562 : Forces 17 181 18 [1,3,8,0,16,15,10,13,17,6,0,9,0,14,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step156563 : Forces 17 181 18 [1,3,8,0,16,15,10,13,0,6,17,9,0,14,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step156564 : Forces 17 181 18 [1,3,8,0,16,15,10,13,0,6,0,9,17,14,5,2] [] Required := by
  refine collision 5 8 12 16 38 ?_
  decide +kernel

theorem step130043 : Forces 17 181 17 [1,3,8,0,16,15,10,13,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step156560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156562⟩, True.intro⟩, step156563⟩, True.intro⟩, step156564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130044 : Forces 17 181 17 [1,3,8,0,0,15,10,13,16,6,0,9,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283586cd5a862d22d682268c41852082902),(1,p 0x1ad6972d6a162108)] ?_
  decide +kernel

theorem step130045 : Forces 17 181 17 [1,3,8,0,0,15,10,13,0,6,16,9,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step130046 : Forces 17 181 17 [1,3,8,0,0,15,10,13,0,6,0,9,16,14,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step102840 : Forces 17 181 16 [1,3,8,0,0,15,10,13,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step130041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130042⟩, step130043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130044⟩, True.intro⟩, step130045⟩, True.intro⟩, step130046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102841 : Forces 17 181 16 [1,3,8,0,0,0,10,13,15,6,0,9,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step102842 : Forces 17 181 16 [1,3,8,0,0,0,10,13,0,6,15,9,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step102843 : Forces 17 181 16 [1,3,8,0,0,0,10,13,0,6,0,9,15,14,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a8b94940949c89e58a41852082902),(1111,p 0x64c5a8b94940949c89e58841842082102),(555,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step82144 : Forces 17 181 15 [1,3,8,0,0,0,10,13,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step102837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102838⟩, step102839⟩, step102840⟩, True.intro⟩, True.intro⟩, step102841⟩, True.intro⟩, step102842⟩, True.intro⟩, step102843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65663 : Forces 17 181 14 [1,3,8,0,0,0,10,13,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step82137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82138⟩, step82139⟩, step82140⟩, True.intro⟩, True.intro⟩, step82141⟩, True.intro⟩, step82142⟩, True.intro⟩, step82143⟩, step82144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82145 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,6,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step82146 : Forces 17 181 15 [1,3,8,14,0,0,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692e520e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51321071e314a)] ?_
  decide +kernel

theorem step102844 : Forces 17 181 16 [1,3,8,0,14,0,10,0,13,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step102845 : Forces 17 181 16 [1,3,8,15,14,0,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d25ca41c99062873103186),(769,p 0x216cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step130047 : Forces 17 181 17 [1,3,8,0,14,15,10,0,13,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step130048 : Forces 17 181 17 [1,3,8,16,14,15,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step130049 : Forces 17 181 17 [1,3,8,0,14,15,10,16,13,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step130050 : Forces 17 181 17 [1,3,8,0,14,15,10,0,13,6,16,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step130051 : Forces 17 181 17 [1,3,8,0,14,15,10,0,13,6,0,9,16,0,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step156565 : Forces 17 181 18 [1,3,8,0,14,15,10,0,13,6,0,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step156566 : Forces 17 181 18 [1,3,8,17,14,15,10,0,13,6,0,9,0,16,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156567 : Forces 17 181 18 [1,3,8,0,14,15,10,17,13,6,0,9,0,16,5,2] [] Required := by
  refine priced 40 [(1,p 0x10a0d61b356a18b48b5a078c41862083102),(3,p 0x10a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step156568 : Forces 17 181 18 [1,3,8,0,14,15,10,0,13,6,17,9,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156569 : Forces 17 181 18 [1,3,8,0,14,15,10,0,13,6,0,9,17,16,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a18b495290712830841468a41852082902),(1,p 0xb96b5084202108)] ?_
  decide +kernel

theorem step130052 : Forces 17 181 17 [1,3,8,0,14,15,10,0,13,6,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step156565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156567⟩, True.intro⟩, True.intro⟩, step156568⟩, True.intro⟩, step156569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102846 : Forces 17 181 16 [1,3,8,0,14,15,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step130047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130049⟩, True.intro⟩, True.intro⟩, step130050⟩, True.intro⟩, step130051⟩, step130052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102847 : Forces 17 181 16 [1,3,8,0,14,0,10,15,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102848 : Forces 17 181 16 [1,3,8,0,14,0,10,0,13,6,15,9,0,0,5,2] [] Required := by
  refine priced 9999 [(117,p 0x430a0d6106ac835435a932620e5ca31478e41872083902),(217,p 0x430a0d6106ac835435a932620e54931478e41872083902),(201,p 0x218506b06b5635aa2e520e4c831468a41852082902),(268,p 0x10c2735835ab2a520e44731468a41852082902),(434,p 0x84d6b489083873182108)] ?_
  decide +kernel

theorem step102849 : Forces 17 181 16 [1,3,8,0,14,0,10,0,13,6,0,9,15,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x42839a41cc4282d43569325a0e54a31478e41872083902),(619,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(309,p 0x42839a41cc366ad431692a520e44731468a41852082902),(103,p 0x39ce16b588420318c)] ?_
  decide +kernel

theorem step102850 : Forces 17 181 16 [1,3,8,0,14,0,10,0,13,6,0,9,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step82147 : Forces 17 181 15 [1,3,8,0,14,0,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102845⟩, True.intro⟩, step102846⟩, True.intro⟩, step102847⟩, True.intro⟩, True.intro⟩, step102848⟩, True.intro⟩, step102849⟩, step102850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102851 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step102852 : Forces 17 181 16 [1,3,8,15,0,14,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x4309ed61b316a18b495290712830f18a40a51852882942)] ?_
  decide +kernel

theorem step130053 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step130054 : Forces 17 181 17 [1,3,8,16,15,14,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step130055 : Forces 17 181 17 [1,3,8,0,15,14,10,16,13,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step130056 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,6,16,9,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x218506b0835641aa1ad499310716830a41488e41872083902),(347,p 0x218506b0835641aa1ad499310714830a41478e41872083902),(116,p 0x218506b0835639aa1ad499310714830a41478e41872083902),(39,p 0x10c2835835ab1ad5192d0714830841478e41872083902)] ?_
  decide +kernel

theorem step130057 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,6,0,9,16,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(370,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902)] ?_
  decide +kernel

theorem step156570 : Forces 17 181 18 [1,3,8,0,15,14,10,0,13,6,0,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step156571 : Forces 17 181 18 [1,3,8,17,15,14,10,0,13,6,0,9,0,16,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step172330 : Forces 17 181 19 [1,3,8,0,15,14,10,17,13,6,0,9,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172331 : Forces 17 181 19 [1,3,8,18,15,14,10,17,13,6,0,9,0,16,5,2] [] Required := by
  refine collision 0 4 7 9 30 ?_
  decide +kernel

theorem step172332 : Forces 17 181 19 [1,3,8,0,15,14,10,17,13,6,18,9,0,16,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step172333 : Forces 17 181 19 [1,3,8,0,15,14,10,17,13,6,0,9,18,16,5,2] [] Required := by
  refine collision 5 8 12 16 41 ?_
  decide +kernel

theorem step156572 : Forces 17 181 18 [1,3,8,0,15,14,10,17,13,6,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step172330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172332⟩, True.intro⟩, step172333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156573 : Forces 17 181 18 [1,3,8,0,15,14,10,0,13,6,17,9,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156574 : Forces 17 181 18 [1,3,8,0,15,14,10,0,13,6,0,9,17,16,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a18b495290712830841468a41852082902),(1,p 0xb96b5084202108)] ?_
  decide +kernel

theorem step130058 : Forces 17 181 17 [1,3,8,0,15,14,10,0,13,6,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step156570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156572⟩, True.intro⟩, True.intro⟩, step156573⟩, True.intro⟩, step156574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102853 : Forces 17 181 16 [1,3,8,0,15,14,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step130053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130055⟩, True.intro⟩, True.intro⟩, step130056⟩, True.intro⟩, step130057⟩, step130058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102854 : Forces 17 181 16 [1,3,8,0,0,14,10,15,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step102855 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,6,15,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step102856 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,6,0,9,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step102857 : Forces 17 181 16 [1,3,8,0,0,14,10,0,13,6,0,9,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step82148 : Forces 17 181 15 [1,3,8,0,0,14,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102852⟩, step102853⟩, True.intro⟩, True.intro⟩, step102854⟩, True.intro⟩, True.intro⟩, step102855⟩, True.intro⟩, step102856⟩, step102857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82149 : Forces 17 181 15 [1,3,8,0,0,0,10,14,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82150 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,6,14,9,0,0,5,2] [] Required := by
  refine priced 10005 [(370,p 0x86141ac20d5906a873526cc41cbaa78e41872083902),(46,p 0x86141ac20d5906a86b5264b41caa278e41872083902),(92,p 0x430a0d60d6ac6b5454a41c89e68a41852082902),(416,p 0x10b66b5854841c79a58841842082102),(439,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step82151 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,6,0,9,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x850734839874d5a862d25ca41c9a278c41852082902),(527,p 0x85073483986cd5a862d25ca41c99e58a41852082902)] ?_
  decide +kernel

theorem step82152 : Forces 17 181 15 [1,3,8,0,0,0,10,0,13,6,0,9,0,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step65664 : Forces 17 181 14 [1,3,8,0,0,0,10,0,13,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step82145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82146⟩, step82147⟩, step82148⟩, True.intro⟩, step82149⟩, True.intro⟩, True.intro⟩, step82150⟩, True.intro⟩, step82151⟩, step82152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65665 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,6,13,9,0,0,5,2] [] Required := by
  refine priced 10006 [(417,p 0x10c2835841ab20d51b64c41caa678e41872083902),(139,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(416,p 0x42d9ad6154c841c79a48841842082102),(278,p 0x42d9ad61544841c7962108),(139,p 0x109ad69544841c6962108),(417,p 0x8420294a)] ?_
  decide +kernel

theorem step65666 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,6,0,9,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab5195ca41c8a268a41852082902)] ?_
  decide +kernel

theorem step65667 : Forces 17 181 14 [1,3,8,0,0,0,10,0,0,6,0,9,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step9858 : Forces 17 181 11 [1,3,8,0,0,0,0,10,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0d9ab5192d282a9a268c41852082902),(2,p 0x218506b0d9ab5192d282a9a268a41852082902),(1,p 0x2174d6b0c98b51525282289a58841842082102),(2,p 0x1ce70b5ac79a294a),(2,p 0x318c)] ?_
  decide +kernel

theorem step9859 : Forces 17 181 11 [1,3,8,0,0,0,0,0,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(403,p 0x218506b0e9ab50d5a4caeaa278c41862083102),(50,p 0x218506b0e9ab50d5a4baaaa278c41852082902),(51,p 0x218506b0e9ab50c5a4baaaa278c41852082902),(151,p 0x218506b0e9ab50c5a4baa9a278c41852082902),(50,p 0x218506b0e9ab50c5a4baa99e68a41852082902),(101,p 0x218506b0d9ab50c5a4baa99e68a41852082902),(630,p 0x109ad68b5ac89e6962108),(151,p 0x3a6b5a2d6b2279a294a),(302,p 0x1e318c)] ?_
  decide +kernel

theorem step9860 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x1d35ad2689e6962108)] ?_
  decide +kernel

theorem step9861 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 9999 [(159,p 0x2141cd20e621416a36caaaa278c41862083102),(459,p 0x2141cd20e61d356a32baa9a278c41852082902),(230,p 0x2141cd20e61b356a32baa99e68a41852082902),(106,p 0x2141cd20e61b356a2a9a289a58841842082102),(283,p 0x2689e6962108),(441,p 0x9a279a294a),(283,p 0x89e318c)] ?_
  decide +kernel

theorem step9862 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b2689e6962108)] ?_
  decide +kernel

theorem step9863 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x42839a861356a32caeaa678c41862083102),(4,p 0x42839a861356a32baeaa278c41862083102),(12,p 0x42839a85d356a32baa9a278c41852082902),(8,p 0x42839a6d9316a2eaa689e58841842082102),(4,p 0x839c6592d6a2a8a279a2108),(2,p 0x20e7192d6b2689e6962108)] ?_
  decide +kernel

theorem step9864 : Forces 17 181 11 [1,3,8,10,0,0,0,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x2141cd430a0b51b6575d51ca40e51872883942),(129,p 0x2141cd4309cb51b6575511ca40e51862883142),(42,p 0x2141cd42e9ab5195d54d11ca40c51862883142),(428,p 0x2141cd42d9ab5195d54d118a40c51852882942),(256,p 0x850734db262d45d54513c52902946),(43,p 0x109ce69b64c5a8aaa8a2314a),(299,p 0x20e7195cb5a8aa289e294a),(171,p 0x739c318c2279a294a)] ?_
  decide +kernel

theorem step9865 : Forces 17 181 11 [1,3,8,0,10,0,0,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(167,p 0x2141cd42d9ab5195d54c831478c41862083102),(500,p 0x2141cd42d9ab5195d544831468c41852082902),(166,p 0x2141cd3ad98b51755544731468a41852082902),(167,p 0x2141cd3ad98b51755344731458a41852082902),(333,p 0x739c6572d6a2689e318c),(1000,p 0x1ce7192d6b2689e318c),(334,p 0x739c2d6b2689e318c),(500,p 0x1e318c)] ?_
  decide +kernel

end Pure17L181
