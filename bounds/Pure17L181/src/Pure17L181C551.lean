import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81137 : Forces 17 181 15 [1,3,8,0,0,0,10,0,6,0,9,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step81138 : Forces 17 181 15 [1,3,8,14,0,0,10,0,6,0,9,13,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 22 ?_
  decide +kernel

theorem step81139 : Forces 17 181 15 [1,3,8,0,14,0,10,0,6,0,9,13,0,0,5,2] [] Required := by
  refine priced 10005 [(541,p 0x86141ac20d59b3549325a0e54931478e41862083102),(270,p 0x86141ac1ad59931492e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101625 : Forces 17 181 16 [1,3,8,0,0,14,10,0,6,0,9,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e29062678c41862083102),(4,p 0x86141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x86141ac1cd59b31492e520e25062278c41852082902),(8,p 0x4309ad6192d492a4a0e21061e58841842082102),(4,p 0x84d6b4b94a49121071a2108),(2,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step101626 : Forces 17 181 16 [1,3,8,15,0,14,10,0,6,0,9,13,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x4309cd60d6acc98a495250712830f18a40a51852882942),(1,p 0x2174d6b0b96a49325071a2948)] ?_
  decide +kernel

theorem step101627 : Forces 17 181 16 [1,3,8,0,15,14,10,0,6,0,9,13,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0x430a0d6106acd9aa4992d0714830941478c41862083102)] ?_
  decide +kernel

theorem step101628 : Forces 17 181 16 [1,3,8,0,0,14,10,15,6,0,9,13,0,0,5,2] [] Required := by
  refine priced 9999 [(225,p 0x430a0d6106acd9aa48c5205a8e29462678c41862083102),(449,p 0x430a0d6106acd98a48c5205a8e29462678c41862083102),(225,p 0x42e9ad61729491648841842082102),(337,p 0x426b5a294a162108)] ?_
  decide +kernel

theorem step101629 : Forces 17 181 16 [1,3,8,0,0,14,10,0,6,15,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step101630 : Forces 17 181 16 [1,3,8,0,0,14,10,0,6,0,9,13,15,0,5,2] [] Required := by
  refine priced 9999 [(526,p 0x42839a41cc20e59b3549325a0e29062678e41862083102),(176,p 0x10a0e6992d492a4a0e21061e58841842082102),(175,p 0x10a0e6992d49264a0e21061e58841842082102),(176,p 0x850734b96a49325071e58841842082102)] ?_
  decide +kernel

theorem step101631 : Forces 17 181 16 [1,3,8,0,0,14,10,0,6,0,9,13,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step81140 : Forces 17 181 15 [1,3,8,0,0,14,10,0,6,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step101625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101626⟩, step101627⟩, True.intro⟩, True.intro⟩, step101628⟩, True.intro⟩, step101629⟩, True.intro⟩, True.intro⟩, step101630⟩, step101631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81141 : Forces 17 181 15 [1,3,8,0,0,0,10,14,6,0,9,13,0,0,5,2] [] Required := by
  refine priced 9998 [(615,p 0x86141ac20d59b354918a40b51caa678c41862083102),(308,p 0x10ba6b585ca52479a58841842082102),(462,p 0x109ad68a5286962108)] ?_
  decide +kernel

theorem step81142 : Forces 17 181 15 [1,3,8,0,0,0,10,0,6,14,9,13,0,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x86141ac20d58d6a86b5264b41caa678e41862083102),(230,p 0x430a0d60d6ac6b545ca41c99e68a41852082902),(231,p 0x2184f6b06b565ca41c99e68a41852082902),(462,p 0x109ad6884207962108),(77,p 0x39ce1a294a)] ?_
  decide +kernel

theorem step81143 : Forces 17 181 15 [1,3,8,0,0,0,10,0,6,0,9,13,14,0,5,2] [] Required := by
  refine priced 10002 [(448,p 0x850734839841cb366a9264b41c9a678c41862083102),(149,p 0x850734839841cb366a925cb41c9a278c41862083102),(149,p 0x42839a39cc325a9254941c89e58841842082102),(150,p 0x2141cd325a9254941c89e58841842082102),(149,p 0x2141cd2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step101632 : Forces 17 181 16 [1,3,8,0,0,0,10,0,6,0,9,13,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41caa678c41862083102),(4,p 0x42835841ab3662925cb41caa278c41862083102),(12,p 0x42835839ab3662925ca41c9a278c41852082902),(8,p 0x2135ac325a9254941c89e58841842082102),(4,p 0x35ad2e529244841c79a2108),(2,p 0x35ad14a5084206962108)] ?_
  decide +kernel

theorem step101633 : Forces 17 181 16 [1,3,8,15,0,0,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529421081a294a)] ?_
  decide +kernel

theorem step128437 : Forces 17 181 17 [1,3,8,0,15,0,10,0,6,0,9,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step128438 : Forces 17 181 17 [1,3,8,16,15,0,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step155358 : Forces 17 181 18 [1,3,8,0,15,16,10,0,6,0,9,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155359 : Forces 17 181 18 [1,3,8,17,15,16,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x8506b073566cc524b948389418420a),(769,p 0xd9ad617294926420e)] ?_
  decide +kernel

theorem step155360 : Forces 17 181 18 [1,3,8,0,15,16,10,17,6,0,9,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step155361 : Forces 17 181 18 [1,3,8,0,15,16,10,0,6,17,9,13,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step155362 : Forces 17 181 18 [1,3,8,0,15,16,10,0,6,0,9,13,17,14,5,2] [] Required := by
  refine collision 4 6 12 14 31 ?_
  decide +kernel

theorem step128439 : Forces 17 181 17 [1,3,8,0,15,16,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step155358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155360⟩, True.intro⟩, step155361⟩, True.intro⟩, True.intro⟩, step155362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128440 : Forces 17 181 17 [1,3,8,0,15,0,10,16,6,0,9,13,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step128441 : Forces 17 181 17 [1,3,8,0,15,0,10,0,6,16,9,13,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step128442 : Forces 17 181 17 [1,3,8,0,15,0,10,0,6,0,9,13,16,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step101634 : Forces 17 181 16 [1,3,8,0,15,0,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step128437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128438⟩, True.intro⟩, step128439⟩, True.intro⟩, step128440⟩, True.intro⟩, step128441⟩, True.intro⟩, True.intro⟩, step128442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128443 : Forces 17 181 17 [1,3,8,0,0,15,10,0,6,0,9,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e29062678c41862083102),(4,p 0x2141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x2141ac1cd59b31492e520e25062278c41852082902),(8,p 0x109ad6192d492a4a0e21061e58841842082102),(4,p 0xd6b4b94a49121071a2108),(2,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step128444 : Forces 17 181 17 [1,3,8,16,0,15,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x109cd60d6acc98a495250712830f18a40a51852882942),(1,p 0x35ad2e52924c841c314a)] ?_
  decide +kernel

theorem step155363 : Forces 17 181 18 [1,3,8,0,16,15,10,0,6,0,9,13,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step155364 : Forces 17 181 18 [1,3,8,17,16,15,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step155365 : Forces 17 181 18 [1,3,8,0,16,15,10,17,6,0,9,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step155366 : Forces 17 181 18 [1,3,8,0,16,15,10,0,6,17,9,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step155367 : Forces 17 181 18 [1,3,8,0,16,15,10,0,6,0,9,13,17,14,5,2] [] Required := by
  refine collision 4 6 12 14 31 ?_
  decide +kernel

theorem step128445 : Forces 17 181 17 [1,3,8,0,16,15,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step155363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155365⟩, True.intro⟩, step155366⟩, True.intro⟩, True.intro⟩, step155367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128446 : Forces 17 181 17 [1,3,8,0,0,15,10,16,6,0,9,13,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step128447 : Forces 17 181 17 [1,3,8,0,0,15,10,0,6,16,9,13,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step128448 : Forces 17 181 17 [1,3,8,0,0,15,10,0,6,0,9,13,16,14,5,2] [] Required := by
  refine priced 4 [(1,p 0xb96a49325071a48841842082102)] ?_
  decide +kernel

theorem step101635 : Forces 17 181 16 [1,3,8,0,0,15,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step128443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128444⟩, step128445⟩, True.intro⟩, True.intro⟩, step128446⟩, True.intro⟩, step128447⟩, True.intro⟩, True.intro⟩, step128448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101636 : Forces 17 181 16 [1,3,8,0,0,0,10,15,6,0,9,13,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step101637 : Forces 17 181 16 [1,3,8,0,0,0,10,0,6,15,9,13,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step101638 : Forces 17 181 16 [1,3,8,0,0,0,10,0,6,0,9,13,15,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x3662925ca41c9a278c41852082902),(1,p 0x325a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step81144 : Forces 17 181 15 [1,3,8,0,0,0,10,0,6,0,9,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step101632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101633⟩, step101634⟩, step101635⟩, True.intro⟩, step101636⟩, True.intro⟩, step101637⟩, True.intro⟩, True.intro⟩, step101638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64566 : Forces 17 181 14 [1,3,8,0,0,0,10,0,6,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step81137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81138⟩, step81139⟩, step81140⟩, True.intro⟩, step81141⟩, True.intro⟩, step81142⟩, True.intro⟩, True.intro⟩, step81143⟩, step81144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64567 : Forces 17 181 14 [1,3,8,0,0,0,10,0,6,0,9,0,13,0,5,2] [] Required := by
  refine priced 10002 [(93,p 0x10a0e6a1418b366a9264b41caa678e41862083102),(277,p 0x10a0e6a1418b366a9264b41caa678c41862083102),(93,p 0x10a0e6a1418b366a925cb41caa678c41862083102),(185,p 0x10a0e69b358b325a9254941c89e58a41842082102),(139,p 0x10a0e69b358b2e5a9254941c89e58841842082102),(417,p 0x10a0e69b358b2e5a924c941c79e58841842082102),(139,p 0x294a1a294a)] ?_
  decide +kernel

theorem step64568 : Forces 17 181 14 [1,3,8,0,0,0,10,0,6,0,9,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

theorem step9448 : Forces 17 181 11 [1,3,8,0,0,0,0,10,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(559,p 0x21861418b36629231482eaa678c41862083102),(24,p 0x2185d358b325a922d48269a268a41852082902),(97,p 0x2185d358b325a922d482689e58a41852082902),(25,p 0x2185b358b325a9229482689e58a41852082902),(24,p 0x2185b358b325a9229482689e58841842082102),(97,p 0x2185b358b325a9229482689a58841842082102),(146,p 0x2185b318b2e5a9229482689a58841842082102),(73,p 0x10b66318294a226962108),(134,p 0x10b66318294a1e6962108),(73,p 0x3ad98c60a52879a294a)] ?_
  decide +kernel

theorem step9449 : Forces 17 181 11 [1,3,8,0,0,0,0,0,6,10,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x1d6cc63089e6962108)] ?_
  decide +kernel

theorem step9450 : Forces 17 181 11 [1,3,8,0,0,0,0,0,6,0,9,10,0,0,5,2] [] Required := by
  refine priced 9999 [(313,p 0x218506b083566cd524caeaa678c41862083102),(312,p 0x218506b083566cc524caeaa278c41862083102),(52,p 0x218506b083566cc524baa9a278c41862083102),(156,p 0x10ba6b585cb5249a679a58841842082102),(417,p 0x109ad68a52889e6962108),(52,p 0x1e318c),(573,p 0x39ce)] ?_
  decide +kernel

theorem step9451 : Forces 17 181 11 [1,3,8,0,0,0,0,0,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 9999 [(285,p 0x2141cd4283166cd524caeaa678c41862083102),(243,p 0x2141cd4283166cd524bae9a678c41862083102),(21,p 0x2141cd366b1664b524ba689e68a41852082902),(223,p 0x2141cd366b165cb524aa689e58841842082102),(143,p 0x2141cd366b165cb524aa679e58841842082102),(81,p 0x2141cd366b165cb5249a679e58841842082102),(142,p 0x2141cd3663165cb5249a679a58841842082102),(224,p 0xa52879a294a),(61,p 0x318c)] ?_
  decide +kernel

theorem step9452 : Forces 17 181 11 [1,3,8,0,0,0,0,0,6,0,9,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c60a52889e6962108)] ?_
  decide +kernel

theorem step3494 : Forces 17 181 10 [1,3,8,0,0,0,0,0,6,0,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(139,p 0x430a0d6216cd524caeaa678e41872083902),(278,p 0x430a0d6216cd524caeaa678c41862083102),(416,p 0x430a0d61b64c524aaa99e68a41852082902),(417,p 0x109ad69954a52499e7962108)] ?_
  decide +kernel

theorem step3495 : Forces 17 181 10 [1,3,8,0,0,0,0,0,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(464,p 0x42839a8616cd524baeaa678c41862083102),(59,p 0x42839a85f6cd524baaaa678c41862083102),(118,p 0x42839a85b64b524baa99e68a41852082902),(33,p 0x42839a75b64b524aa699e58a41842082102),(91,p 0x42839a75b64b524aa679e58841842082102),(33,p 0x42839a75b5cb524aa679e58841842082102),(262,p 0x42839a6d95cb524aa679e58841842082102),(13,p 0x42739a6d754a5249a279a2108),(72,p 0x6318294a1e318c)] ?_
  decide +kernel

theorem step3496 : Forces 17 181 10 [1,3,8,0,0,0,0,0,6,0,0,0,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d95ca52889e6962108)] ?_
  decide +kernel

theorem step2028 : Forces 17 181 9 [1,3,0,8,0,0,0,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(106,p 0x86186174d524caeba641483c718838c2),(123,p 0x8618616cc524caeaa2394834618830c2),(65,p 0x8618616cc524baeaa2394834618830c2),(204,p 0x86185d64c524baa99e394834518828c2),(90,p 0x86185d64c524baa99e39482c518828c2),(204,p 0x86185b64c524baa99e39482c518828c2),(237,p 0x8616d964b524aa689a314824418820c2),(8,p 0x85b6595ca5249a2796294824418820c2),(147,p 0x739c2d6b1e318c)] ?_
  decide +kernel

theorem step3497 : Forces 17 181 10 [1,3,0,0,8,0,0,0,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 282 [(4,p 0x8618616cc524caea92628f34618830c2),(4,p 0x8618616cc524baea90628f34618830c2),(12,p 0x86185d6cc524baa990628f34518828c2),(8,p 0x8616d964b524aa688e628b24418820c2),(4,p 0x85b6595ca5248a278c62891c318818c2),(2,p 0x85b657294a2278c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
