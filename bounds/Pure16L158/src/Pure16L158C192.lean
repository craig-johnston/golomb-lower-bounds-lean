import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1829 : Forces 16 158 10 [1,6,8,0,0,4,0,0,0,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7d95d728e62678c41862083102),(4,p 0x1f7df6d95d524e62278c41852082902),(4,p 0x1f7d95d755320e61e58841842082102),(2,p 0x7d95d54d11ce7162108)] ?_
  decide +kernel

theorem step1830 : Forces 16 158 10 [1,6,8,9,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0xfbefbecaeb9473131ca40c51862883142),(270,p 0xfbefbacaea9473111ca40c51862883142),(91,p 0xfbefb6caea9473111ca40c51862883142),(450,p 0x1f7db65755324e61e3148),(270,p 0x7d95d74d33c7398314a)] ?_
  decide +kernel

theorem step1831 : Forces 16 158 10 [1,6,8,0,9,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 40 [(2,p 0xfbefbecaeb94730939478c41862083102),(1,p 0xfbefb2caea92730939478c41852082902),(2,p 0x1f65755344739c2108),(1,p 0x36631855344739c2108)] ?_
  decide +kernel

theorem step1832 : Forces 16 158 10 [1,6,8,0,0,4,9,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(9,p 0xfbefbefb25a0e2d062a88e41872083902),(245,p 0xfbefbedb25a0e2d062688e41872083902),(189,p 0xfbefbecae520e29062678e41862083102),(151,p 0xfbefb2baa4a0e25061e68a41842082102),(292,p 0xfbecb2baa4a0e25061e58841842082102),(28,p 0xfbecb2ba64a0e21061e58841842082102),(19,p 0x3efb2baa99083884187922106),(339,p 0x1f6575532108162108)] ?_
  decide +kernel

theorem step4821 : Forces 16 158 11 [1,6,8,0,0,4,0,9,0,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbec96941728e62678c41862083102),(4,p 0xfbefb6c96941524e62278c41852082902),(4,p 0xfbecaeb94941320e61e58841842082102),(2,p 0xfb2baa4a521ce7162108)] ?_
  decide +kernel

theorem step4822 : Forces 16 158 11 [1,6,8,10,0,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x7df7df64b4a0b9473131ca40c51862883142),(270,p 0x7df7dd64b4a0a9473111ca40c51862883142),(91,p 0x7df7db64b4a0a9473111ca40c51862883142),(450,p 0xfbedb2b94941324e61e3148),(270,p 0x3ecaeba64a503c7398314a)] ?_
  decide +kernel

theorem step4823 : Forces 16 158 11 [1,6,8,0,10,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step4824 : Forces 16 158 11 [1,6,8,0,0,4,10,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step4825 : Forces 16 158 11 [1,6,8,0,0,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(155,p 0x7df7df314918a41528e62678c41862083102),(233,p 0x7df7d9314916a41528e62268c41862083102),(232,p 0x7df7d9314916a41524e62268c41852082902),(310,p 0x7df6d92d4914a41324e61e68841842082102),(26,p 0x7df6572d4914a41320e61a58841842082102),(336,p 0xfb2cae52924473986922106),(207,p 0x3ecaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step4826 : Forces 16 158 11 [1,6,8,0,0,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine priced 10002 [(68,p 0x7df7cf5a8c98941728e62678c41862083102),(135,p 0x7df7cf5a8c98941528e62678c41862083102),(135,p 0x7df7cf5a8c96941528e62678c41862083102),(135,p 0x7df7cf5a8c96941528e62278c41862083102),(68,p 0x7df7cd5a8c96941528e62278c41862083102),(337,p 0x7df64c5a8b94941320e61e68841842082102),(203,p 0x1f6d92d6a2a4a504483986922106),(270,p 0x1f6572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step4827 : Forces 16 158 11 [1,6,8,0,0,4,0,9,0,0,10,0,0,3,2] [] Required := by
  refine priced 10001 [(169,p 0x7df3d8b3ec98941728e62678c41862083102),(106,p 0x7df3d8b3ec96941528e62278c41862083102),(149,p 0x7df3d8b36c96941528e62278c41862083102),(212,p 0x7df3d8b32b96941324e62268c41852082902),(169,p 0x7df3d8b32b96941324e61e68a41842082102),(339,p 0x1f64c62cbaa4a504483986922106),(254,p 0x1f64c62cbaa4a504473986922106)] ?_
  decide +kernel

theorem step4828 : Forces 16 158 11 [1,6,8,0,0,4,0,9,0,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(26,p 0x7cf6b0fbec9894172ce62689041872083902),(312,p 0x7cf6b0fbec98941528e62678c41862083102),(233,p 0x7cf6b0fb6c96941528e62278c41862083102),(113,p 0x7cf6b0fb2b94941324e61e68841842082102),(225,p 0x7cf6b0cb2b94941324e61e68841842082102),(208,p 0x1f3dac32baa4a504483986922106)] ?_
  decide +kernel

theorem step4829 : Forces 16 158 11 [1,6,8,0,0,4,0,9,0,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step1833 : Forces 16 158 10 [1,6,8,0,0,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4822⟩, step4823⟩, True.intro⟩, step4824⟩, True.intro⟩, step4825⟩, step4826⟩, step4827⟩, step4828⟩, step4829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4830 : Forces 16 158 11 [1,6,8,0,0,4,0,0,9,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925d728e62678c41862083102),(4,p 0xfbefb662925d524e62278c41852082902),(4,p 0xfbecae5a9255320e61e58841842082102),(2,p 0xfb2b94a5111ce7162108)] ?_
  decide +kernel

theorem step4831 : Forces 16 158 11 [1,6,8,10,0,4,0,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x7df7df31492eb9473131ca40c51862883142),(270,p 0x7df7dd31492ea9473111ca40c51862883142),(91,p 0x7df7db31492ea9473111ca40c51862883142),(450,p 0xfbedb25a9255324e61e3148),(270,p 0xfb2b96a5133c7398314a)] ?_
  decide +kernel

theorem step4832 : Forces 16 158 11 [1,6,8,0,10,4,0,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step4833 : Forces 16 158 11 [1,6,8,0,0,4,10,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step4834 : Forces 16 158 11 [1,6,8,0,0,4,0,10,9,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(155,p 0x7df7df314918a41528e62678c41862083102),(233,p 0x7df7d9314916a41528e62268c41862083102),(232,p 0x7df7d9314916a41524e62268c41852082902),(310,p 0x7df6d92d4914a41324e61e68841842082102),(26,p 0x7df6572d4914a41320e61a58841842082102),(336,p 0xfb2cae52924473986922106),(207,p 0x3ecaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step4835 : Forces 16 158 11 [1,6,8,0,0,4,0,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x7df7cf5a862d25d728e62678c41862083102),(270,p 0x7df7ce5a862d25d528e62278c41862083102),(91,p 0x7df7cd5a862d25d528e62278c41862083102),(450,p 0x7df6cc5a85ad255324e61e68841842082102),(270,p 0x3ecae5ad44cf1ce61a2108)] ?_
  decide +kernel

theorem step10138 : Forces 16 158 12 [1,6,8,0,0,4,0,0,9,0,10,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step10139 : Forces 16 158 12 [1,6,8,11,0,4,0,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x3ef9ec59f31492eb9473131ca40c51862883142),(270,p 0x3ef9ec59d31492ea9473111ca40c51862883142),(91,p 0x3ef9ec59b31492ea9473111ca40c51862883142),(450,p 0x7df358b325a9255324e61e3148),(270,p 0x1f318c16a5133c7398314a)] ?_
  decide +kernel

theorem step10140 : Forces 16 158 12 [1,6,8,0,11,4,0,0,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10141 : Forces 16 158 12 [1,6,8,0,0,4,11,0,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step10142 : Forces 16 158 12 [1,6,8,0,0,4,0,11,9,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ec599314916a41524e62268c41852082902),(834,p 0x7d9318b2e52924473986922106)] ?_
  decide +kernel

theorem step10143 : Forces 16 158 12 [1,6,8,0,0,4,0,0,9,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(115,p 0x3ef9ec58f6287b126572ce62678e41862083102),(460,p 0x3ef9ec58f62863125d728e62678c41862083102),(230,p 0xfbe631655320e61e58841842082102),(459,p 0x3ec98c5933c73986922106)] ?_
  decide +kernel

theorem step10144 : Forces 16 158 12 [1,6,8,0,0,4,0,0,9,0,10,11,0,3,2] [] Required := by
  refine priced 10005 [(163,p 0x3e7b583dab3e6a926572ce62678e41862083102),(82,p 0x3e7b583dab3e62925d728e62678c41862083102),(286,p 0x3e7b583dab3662925d528e62278c41862083102),(204,p 0x3e7b583dab32629255324e62268a41842082102),(41,p 0x3e7b583dab32629255324e61e68a41842082102),(204,p 0x3e7b583dab325a9255324e61e68841842082102)] ?_
  decide +kernel

theorem step10145 : Forces 16 158 12 [1,6,8,0,0,4,0,0,9,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step4836 : Forces 16 158 11 [1,6,8,0,0,4,0,0,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step10138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10139⟩, step10140⟩, True.intro⟩, step10141⟩, step10142⟩, True.intro⟩, step10143⟩, True.intro⟩, step10144⟩, step10145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4837 : Forces 16 158 11 [1,6,8,0,0,4,0,0,9,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(26,p 0x7cf6b0fbe6a9265528e62678c41862083102),(498,p 0x7cf6b0fba62925d528e62678c41862083102),(167,p 0x7cf6b0fb2629255324e61e68a41842082102),(76,p 0x7cf6b0db25a9255324e61e58841842082102),(307,p 0x7cf6b0cb25a9255320e61e58841842082102),(39,p 0x1f3dac32b94a4934473986922106),(25,p 0xf6b4baa529244f1ce61a2108)] ?_
  decide +kernel

theorem step4838 : Forces 16 158 11 [1,6,8,0,0,4,0,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step1834 : Forces 16 158 10 [1,6,8,0,0,4,0,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4831⟩, step4832⟩, True.intro⟩, step4833⟩, step4834⟩, True.intro⟩, step4835⟩, step4836⟩, step4837⟩, step4838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1835 : Forces 16 158 10 [1,6,8,0,0,4,0,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 101 [(1,p 0xfbef9eb5195d728e62678c41862083102),(1,p 0xfbef9eb5195d528e62278c41862083102),(4,p 0xfbef9cb5195d528e62278c41862083102),(4,p 0xfbec98b51755320e61e58841842082102),(3,p 0xfb2b96b5154d11ce61a2108)] ?_
  decide +kernel

theorem step1836 : Forces 16 158 10 [1,6,8,0,0,4,0,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(270,p 0xfbe7b167d95d728e62678c41862083102),(271,p 0xfbe7b166d95d528e62278c41862083102),(270,p 0xfbe7b1665755324e61e68a41842082102),(540,p 0x3ec98c5975534473986922106)] ?_
  decide +kernel

theorem step1837 : Forces 16 158 10 [1,6,8,0,0,4,0,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 10004 [(56,p 0xf9ed61f7d965728e62678e41862083102),(142,p 0xf9ed61f7d965528e62678e41862083102),(141,p 0xf9ed61f7d95d528e62678c41862083102),(113,p 0xf9ed61f7d95d528e62278c41862083102),(85,p 0xf9ed61f6d95d528e62278c41862083102),(452,p 0xf9ed61b65755324e61e68841842082102),(113,p 0xf9cd6195554d11ce61a2108)] ?_
  decide +kernel

theorem step1838 : Forces 16 158 10 [1,6,8,0,0,4,0,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 12 15 14 ?_
  decide +kernel

theorem step845 : Forces 16 158 9 [1,6,8,0,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step1830⟩, step1831⟩, True.intro⟩, step1832⟩, step1833⟩, step1834⟩, step1835⟩, step1836⟩, step1837⟩, step1838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step846 : Forces 16 158 9 [1,6,0,8,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x1f7df7d95d728e622394834618830c2),(278,p 0x1f7df6d95d728e622394834618830c2),(555,p 0x1f7db5d755320e61e314824418820c2)] ?_
  decide +kernel

theorem step847 : Forces 16 158 9 [1,6,0,0,8,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(485,p 0x1f7df7d95d728e612728f34618830c2),(242,p 0x1f7df6d95d528e612728f34618830c2),(121,p 0x1f7d95554d11ce60e728b1c318818c2),(304,p 0x3ecaeaa688e73891c318818c2),(121,p 0x1b318c264210)] ?_
  decide +kernel

theorem step848 : Forces 16 158 9 [1,6,0,0,0,4,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x1f7df7d95cb41c520c4cf3c618830c2),(171,p 0x1f7df65754941c4a0c3cd24418820c2),(342,p 0x1f7d95d754941c420c3cb24418820c2),(85,p 0x3ecaeaa642102c91c318818c2)] ?_
  decide +kernel

theorem step1839 : Forces 16 158 10 [1,6,0,0,0,4,0,8,0,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7d92d282e51cc4cf34618830c2),(4,p 0x1f7df6d92d282a49cc44f34518828c2),(4,p 0x1f7d95d729282641cc3cb24418820c2),(2,p 0x1f6575494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step4839 : Forces 16 158 11 [1,6,9,0,0,4,0,8,0,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbec96941728e62678c41862083102),(4,p 0xfbefb6c96941524e62278c41852082902),(4,p 0xfbecaeb94941320e61e58841842082102),(2,p 0xfb2baa4a521ce7162108)] ?_
  decide +kernel

theorem step4840 : Forces 16 158 11 [1,6,9,10,0,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x7df7df64b4a0b9473131ca40c51862883142),(270,p 0x7df7dd64b4a0a9473111ca40c51862883142),(91,p 0x7df7db64b4a0a9473111ca40c51862883142),(450,p 0xfbedb2b94941324e61e3148),(270,p 0x3ecaeba64a503c7398314a)] ?_
  decide +kernel

theorem step4841 : Forces 16 158 11 [1,6,9,0,10,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(580,p 0x7df7df64b4a0b94730939478c41862083102),(145,p 0x7df7d95cb4a0a94730939478c41862083102),(72,p 0x3ecaeaa64a504473982108),(507,p 0x3ecaea92948739c2108),(218,p 0xc6304a52)] ?_
  decide +kernel

theorem step4842 : Forces 16 158 11 [1,6,9,0,0,4,10,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x7df7df64b4a05a4e29262678c41862083102),(270,p 0x7df7dd64b4a0524e29262278c41862083102),(91,p 0x7df7db64b4a0524e29262278c41862083102),(450,p 0x7df6d95ca4a04a4e25261e68841842082102),(270,p 0x1f6575d325281a2108)] ?_
  decide +kernel

theorem step4843 : Forces 16 158 11 [1,6,9,0,0,4,0,8,10,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(171,p 0x7df7df314918a41728e62678c41862083102),(17,p 0x7df7df314918a41528e62678c41862083102),(273,p 0x7df7db314916a41528e62678c41862083102),(409,p 0x7df7592d4916a41324e61e68a41842082102),(52,p 0x7df6572d4914a41324e61e68841842082102),(119,p 0x7df6572d4914a41320e61a58841842082102),(239,p 0x3ecaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step4844 : Forces 16 158 11 [1,6,9,0,0,4,0,8,0,10,0,0,0,3,2] [] Required := by
  refine priced 10002 [(68,p 0x7df7cf5a8c98941728e62678c41862083102),(135,p 0x7df7cf5a8c98941528e62678c41862083102),(135,p 0x7df7cf5a8c96941528e62678c41862083102),(135,p 0x7df7cf5a8c96941528e62278c41862083102),(68,p 0x7df7cd5a8c96941528e62278c41862083102),(337,p 0x7df64c5a8b94941320e61e68841842082102),(203,p 0x1f6d92d6a2a4a504483986922106),(270,p 0x1f6572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step4845 : Forces 16 158 11 [1,6,9,0,0,4,0,8,0,0,10,0,0,3,2] [] Required := by
  refine priced 10001 [(169,p 0x7df3d8b3ec98941728e62678c41862083102),(106,p 0x7df3d8b3ec96941528e62278c41862083102),(149,p 0x7df3d8b36c96941528e62278c41862083102),(212,p 0x7df3d8b32b96941324e62268c41852082902),(169,p 0x7df3d8b32b96941324e61e68a41842082102),(339,p 0x1f64c62cbaa4a504483986922106),(254,p 0x1f64c62cbaa4a504473986922106)] ?_
  decide +kernel

theorem step4846 : Forces 16 158 11 [1,6,9,0,0,4,0,8,0,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(26,p 0x7cf6b0fbec9894172ce62689041872083902),(312,p 0x7cf6b0fbec98941528e62678c41862083102),(233,p 0x7cf6b0fb6c96941528e62278c41862083102),(113,p 0x7cf6b0fb2b94941324e61e68841842082102),(225,p 0x7cf6b0cb2b94941324e61e68841842082102),(208,p 0x1f3dac32baa4a504483986922106)] ?_
  decide +kernel

theorem step4847 : Forces 16 158 11 [1,6,9,0,0,4,0,8,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1840 : Forces 16 158 10 [1,6,9,0,0,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4840⟩, step4841⟩, True.intro⟩, step4842⟩, True.intro⟩, step4843⟩, step4844⟩, step4845⟩, step4846⟩, step4847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1841 : Forces 16 158 10 [1,6,0,9,0,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(14,p 0xfbefbec9894172ce62649483c718838c2),(48,p 0xfbefbec96941728e626414834618830c2),(310,p 0xfbefbec96941728e622414834618830c2),(48,p 0xfbefb6b96941528e622414834618830c2),(72,p 0xfbefb6b96941524e622394834618830c2),(248,p 0xfbeeb2b96941324e61e31482c418820c2),(33,p 0xfbedaeb94941324e61e314824418820c2),(320,p 0xfbecaeb94941320e61a314824418820c2),(33,p 0xfbecaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step1842 : Forces 16 158 10 [1,6,0,0,9,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(53,p 0xfbefbec98941728e612729134618830c2),(52,p 0xfbefbec96941728e612729134618830c2),(421,p 0xfbefbec96941528e612729134618830c2),(106,p 0xfbefbec96941528e612728f34618830c2),(52,p 0xfbefb6c96941528e612728d34618830c2),(53,p 0xfbefb2c96941524e612728d34518828c2),(52,p 0xfbecaea94941320e60e728b1c318818c2),(369,p 0x7d95d54c94a039ce1c318818c2)] ?_
  decide +kernel

theorem step1843 : Forces 16 158 10 [1,6,0,0,0,4,9,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(164,p 0xfbefbec98940b49c5a4c4d13c718838c2),(65,p 0xfbefbec96940b49c5a4c4d13c618830c2),(164,p 0xfbefbec96940b49c524c4513c618830c2),(33,p 0xfbeeb2b94940a49c4a4c44f24418820c2),(65,p 0xfbeeb2b94940949c4a4c44d24418820c2),(262,p 0xfbedb2b94940949c4a4c44d24418820c2),(33,p 0xfbedb2b94940949c4a4c44b24418820c2),(229,p 0xfbedb2b94940949c4a4c3cb24418820c2),(278,p 0xfb2baa4a522c91c318818c2)] ?_
  decide +kernel

theorem step1844 : Forces 16 158 10 [1,6,0,0,0,4,0,8,9,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(165,p 0xfbefbe629231482e51cc4cf34618830c2),(165,p 0xfbefba62922d482a51cc4cf34618830c2),(110,p 0xfbefb662922d482a51cc4cf34618830c2),(384,p 0xfbeeb25a922d482649cc3cd2c418820c2),(55,p 0xfbedb25a922d482649cc3cd2c418820c2),(110,p 0xfbecae5a9229482649cc3cd24418820c2),(55,p 0xfbecae5a9229482641cc34d24418820c2),(220,p 0x7d95d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step1845 : Forces 16 158 10 [1,6,0,0,0,4,0,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(256,p 0xfbef9eb5192d282e51cc4cf34618830c2),(257,p 0xfbef9eb5192d282a51cc44f34618830c2),(513,p 0xfbec98b51729282641cc3cd24418820c2),(256,p 0xfb2b96b51525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step1846 : Forces 16 158 10 [1,6,0,0,0,4,0,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(160,p 0xfbe7b167d931282e59cc4d13c618830c2),(64,p 0xfbe7b167d92d282e51cc44f34618830c2),(193,p 0xfbe7b167592d282a51cc44f34618830c2),(320,p 0xfbe7b166572d282649cc44d34418820c2),(160,p 0xfbe7b166572d282649cc3cd2c418820c2),(289,p 0x3e63185d525282239cc34924318818c2)] ?_
  decide +kernel

theorem step1847 : Forces 16 158 10 [1,6,0,0,0,4,0,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0xf9ed61f7d931282a51cc4cf34618830c2),(371,p 0xf9ed61f6572d282a49cc44d2c518828c2),(370,p 0xf9ed61965529282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step1848 : Forces 16 158 10 [1,6,0,0,0,4,0,8,0,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(81,p 0x7df7d92d282e51cc4d134618830c2),(268,p 0x7df7d92d282a51cc4cf34618830c2),(108,p 0x7df7d92d282a51cc44f34618830c2),(134,p 0x7df6572d282649cc44d2c418820c2),(431,p 0x7db5d729282641cc3cd24418820c2),(107,p 0x6575d525282239cc34924318818c2),(161,p 0x6575d525282239cc3491c318818c2),(81,p 0x5d525291218c6)] ?_
  decide +kernel

theorem step849 : Forces 16 158 9 [1,6,0,0,0,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1840⟩, step1841⟩, step1842⟩, True.intro⟩, step1843⟩, True.intro⟩, step1844⟩, step1845⟩, step1846⟩, step1847⟩, step1848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1849 : Forces 16 158 10 [1,6,0,0,0,4,0,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524bae51cc4cf34618830c2),(4,p 0x1f7df6cc524baa49cc44f34518828c2),(4,p 0x1f7d95cb524aa641cc3cb24418820c2),(2,p 0x1f657294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4848 : Forces 16 158 11 [1,6,9,0,0,4,0,0,8,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925d728e62678c41862083102),(4,p 0xfbefb662925d524e62278c41852082902),(4,p 0xfbecae5a9255320e61e58841842082102),(2,p 0xfb2b94a5111ce7162108)] ?_
  decide +kernel

theorem step4849 : Forces 16 158 11 [1,6,9,10,0,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x7df7df31492eb9473131ca40c51862883142),(270,p 0x7df7dd31492ea9473111ca40c51862883142),(91,p 0x7df7db31492ea9473111ca40c51862883142),(450,p 0xfbedb25a9255324e61e3148),(270,p 0xfb2b96a5133c7398314a)] ?_
  decide +kernel

theorem step4850 : Forces 16 158 11 [1,6,9,0,10,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x7df7df31492eb94730939478c41862083102),(180,p 0x7df7d931492ea94730939478c41862083102),(180,p 0xfb2b94a5133c73982108),(450,p 0x3ecae529444739c2108)] ?_
  decide +kernel

theorem step4851 : Forces 16 158 11 [1,6,9,0,0,4,10,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(287,p 0x7df7df3949325a0e2d062688e41872083902),(96,p 0x7df7db31492e520e29062278e41862083102),(574,p 0x7df6d92d492a4a0e25061e68841842082102),(287,p 0x3ecae529421081a2108),(48,p 0x3ecae52942108162108)] ?_
  decide +kernel

theorem step4852 : Forces 16 158 11 [1,6,9,0,0,4,0,10,8,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(171,p 0x7df7df314918a41728e62678c41862083102),(17,p 0x7df7df314918a41528e62678c41862083102),(273,p 0x7df7db314916a41528e62678c41862083102),(409,p 0x7df7592d4916a41324e61e68a41842082102),(52,p 0x7df6572d4914a41324e61e68841842082102),(119,p 0x7df6572d4914a41320e61a58841842082102),(239,p 0x3ecaea94a48f1ce61a2108)] ?_
  decide +kernel

theorem step4853 : Forces 16 158 11 [1,6,9,0,0,4,0,0,8,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x7df7cf5a862d25d728e62678c41862083102),(270,p 0x7df7ce5a862d25d528e62278c41862083102),(91,p 0x7df7cd5a862d25d528e62278c41862083102),(450,p 0x7df6cc5a85ad255324e61e68841842082102),(270,p 0x3ecae5ad44cf1ce61a2108)] ?_
  decide +kernel

theorem step10146 : Forces 16 158 12 [1,6,9,0,0,4,0,0,8,0,10,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step10147 : Forces 16 158 12 [1,6,9,11,0,4,0,0,8,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x3ef9ec59f31492eb9473131ca40c51862883142),(270,p 0x3ef9ec59d31492ea9473111ca40c51862883142),(91,p 0x3ef9ec59b31492ea9473111ca40c51862883142),(450,p 0x7df358b325a9255324e61e3148),(270,p 0x1f318c16a5133c7398314a)] ?_
  decide +kernel

theorem step10148 : Forces 16 158 12 [1,6,9,0,11,4,0,0,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step10149 : Forces 16 158 12 [1,6,9,0,0,4,11,0,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step10150 : Forces 16 158 12 [1,6,9,0,0,4,0,11,8,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(83,p 0x3ef9ec59f314918a41728e62678c41862083102),(250,p 0x3ef9ec59d314916a41528e62678c41862083102),(167,p 0x3ef9ec599314916a41528e62278c41862083102),(333,p 0x3ef9ec5992d4916a41324e61e68a41842082102),(584,p 0x7d9318b2e52924473986922106)] ?_
  decide +kernel

theorem step10151 : Forces 16 158 12 [1,6,9,0,0,4,0,0,8,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(115,p 0x3ef9ec58f6287b126572ce62678e41862083102),(460,p 0x3ef9ec58f62863125d728e62678c41862083102),(230,p 0xfbe631655320e61e58841842082102),(459,p 0x3ec98c5933c73986922106)] ?_
  decide +kernel

theorem step10152 : Forces 16 158 12 [1,6,9,0,0,4,0,0,8,0,10,11,0,3,2] [] Required := by
  refine priced 10005 [(163,p 0x3e7b583dab3e6a926572ce62678e41862083102),(82,p 0x3e7b583dab3e62925d728e62678c41862083102),(286,p 0x3e7b583dab3662925d528e62278c41862083102),(204,p 0x3e7b583dab32629255324e62268a41842082102),(41,p 0x3e7b583dab32629255324e61e68a41842082102),(204,p 0x3e7b583dab325a9255324e61e68841842082102)] ?_
  decide +kernel

theorem step10153 : Forces 16 158 12 [1,6,9,0,0,4,0,0,8,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4854 : Forces 16 158 11 [1,6,9,0,0,4,0,0,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step10146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10147⟩, step10148⟩, True.intro⟩, step10149⟩, step10150⟩, True.intro⟩, step10151⟩, True.intro⟩, step10152⟩, step10153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4855 : Forces 16 158 11 [1,6,9,0,0,4,0,0,8,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(26,p 0x7cf6b0fbe6a9265528e62678c41862083102),(498,p 0x7cf6b0fba62925d528e62678c41862083102),(167,p 0x7cf6b0fb2629255324e61e68a41842082102),(76,p 0x7cf6b0db25a9255324e61e58841842082102),(307,p 0x7cf6b0cb25a9255320e61e58841842082102),(39,p 0x1f3dac32b94a4934473986922106),(25,p 0xf6b4baa529244f1ce61a2108)] ?_
  decide +kernel

theorem step4856 : Forces 16 158 11 [1,6,9,0,0,4,0,0,8,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1850 : Forces 16 158 10 [1,6,9,0,0,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4849⟩, step4850⟩, True.intro⟩, step4851⟩, step4852⟩, True.intro⟩, step4853⟩, step4854⟩, step4855⟩, step4856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1851 : Forces 16 158 10 [1,6,0,9,0,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(94,p 0xfbefbe7a926572ce62641483c718838c2),(11,p 0xfbefbe7a925d72ce62641483c718838c2),(94,p 0xfbefbe7a925d72ce62641483c618830c2),(299,p 0xfbefb662925d528e622394834618830c2),(133,p 0xfbefb25a9255324e61e39482c418820c2),(16,p 0xfbecae5a9255324e61a314824418820c2),(432,p 0xfbecae5a9255320e61a314824418820c2),(143,p 0xd6b45ad6)] ?_
  decide +kernel

theorem step1852 : Forces 16 158 10 [1,6,0,0,9,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 196 [(5,p 0xfbefbe6a925d528e612728f34618830c2),(3,p 0xfbefb662925d528e612728f34618830c2),(4,p 0xfbefb662925d524e612728f34518828c2),(1,p 0xfbefb662925d524e610728f2c518828c2),(3,p 0xfbefb262925d524e610728f2c518828c2),(8,p 0x7d95d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step1853 : Forces 16 158 10 [1,6,0,0,0,4,9,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(198,p 0xfbefbe7a9264b41c5a0c5513c718838c2),(98,p 0xfbefbe6a925cb41c5a0c4d13c718838c2),(99,p 0xfbefb662925ca41c520c4cf3c618830c2),(346,p 0xfbeeb25a9254941c4a0c3cd24418820c2),(99,p 0xfbecae5a9254941c420c3cd24418820c2),(49,p 0xfbecae5a9254941c420c3cb24418820c2),(99,p 0xfbecae5a924c941c420c3cb24418820c2),(172,p 0x7d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step1854 : Forces 16 158 10 [1,6,0,0,0,4,0,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(165,p 0xfbefbe629231482e51cc4cf34618830c2),(165,p 0xfbefba62922d482a51cc4cf34618830c2),(110,p 0xfbefb662922d482a51cc4cf34618830c2),(384,p 0xfbeeb25a922d482649cc3cd2c418820c2),(55,p 0xfbedb25a922d482649cc3cd2c418820c2),(110,p 0xfbecae5a9229482649cc3cd24418820c2),(55,p 0xfbecae5a9229482641cc34d24418820c2),(220,p 0x7d95d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step1855 : Forces 16 158 10 [1,6,0,0,0,4,0,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(25,p 0xfbef9eb50f5a4cae59cc5513c718838c2),(49,p 0xfbef9eb50d5a4cae51cc4cf34618830c2),(247,p 0xfbef9eb50d5a4bae51cc4cf34618830c2),(148,p 0xfbef9ab50c5a4baa51cc44f34618830c2),(543,p 0xfbec98b50b5a4aa641cc3cd24418820c2),(50,p 0xfbec96b50b5a4aa641cc3cd24418820c2),(247,p 0x7d95cb5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step4857 : Forces 16 158 11 [1,6,0,0,0,4,0,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10154 : Forces 16 158 12 [1,6,10,0,0,4,0,0,8,0,9,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step10155 : Forces 16 158 12 [1,6,10,11,0,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(455,p 0x3ef9ec59b31492ea9473111ca40c51862883142),(454,p 0xfbe7b1664b524ba649cc3c62903146),(455,p 0x1f64c62cb96a493447398314a)] ?_
  decide +kernel

theorem step10156 : Forces 16 158 12 [1,6,10,0,11,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 9998 [(472,p 0x3ef9ec59f31492eb94730939478c41862083102),(158,p 0x3ef9ec59d31492ea92730939478c41862083102),(157,p 0x3ef9ec59931492e992730839468c41852082902),(158,p 0x7d9318b16a5113c73982108),(79,p 0x7cc630529444739c2108),(472,p 0x35ad2239ce)] ?_
  decide +kernel

theorem step10157 : Forces 16 158 12 [1,6,10,0,0,4,11,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(343,p 0x3ef9ec59f3d49325a0e2d062688e41872083902),(83,p 0x3ef9ec59931492e520e29062678e41862083102),(110,p 0x3ef9ec5992d492a4a0e25061e68841842082102),(357,p 0x3ef9ac5972d492a4a0e25061e68841842082102),(41,p 0x7cc630529425081a2108),(165,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step10158 : Forces 16 158 12 [1,6,10,0,0,4,0,11,8,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(83,p 0x3ef9ec59f314918a41728e62678c41862083102),(250,p 0x3ef9ec59d314916a41528e62678c41862083102),(167,p 0x3ef9ec599314916a41528e62278c41862083102),(333,p 0x3ef9ec5992d4916a41324e61e68a41842082102),(584,p 0x7d9318b2e52924473986922106)] ?_
  decide +kernel

theorem step10159 : Forces 16 158 12 [1,6,10,0,0,4,0,0,8,11,9,0,0,3,2] [] Required := by
  refine priced 10003 [(115,p 0x3ef9ec58f6287b126572ce62678e41862083102),(460,p 0x3ef9ec58f62863125d728e62678c41862083102),(230,p 0xfbe631655320e61e58841842082102),(459,p 0x3ec98c5933c73986922106)] ?_
  decide +kernel

theorem step10160 : Forces 16 158 12 [1,6,10,0,0,4,0,0,8,0,9,11,0,3,2] [] Required := by
  refine priced 10005 [(163,p 0x3e7b583dab3e6a926572ce62678e41862083102),(82,p 0x3e7b583dab3e62925d728e62678c41862083102),(286,p 0x3e7b583dab3662925d528e62278c41862083102),(204,p 0x3e7b583dab32629255324e62268a41842082102),(41,p 0x3e7b583dab32629255324e61e68a41842082102),(204,p 0x3e7b583dab325a9255324e61e68841842082102)] ?_
  decide +kernel

theorem step10161 : Forces 16 158 12 [1,6,10,0,0,4,0,0,8,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4858 : Forces 16 158 11 [1,6,10,0,0,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step10154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10155⟩, step10156⟩, True.intro⟩, step10157⟩, step10158⟩, True.intro⟩, step10159⟩, True.intro⟩, step10160⟩, step10161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4859 : Forces 16 158 11 [1,6,0,10,0,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x7df3d8b3e62925d728e622394834618830c2),(321,p 0x7df3d8b3a62925d528e622394834618830c2),(64,p 0x7df3d8b325a9255324e61e314824418820c2),(385,p 0x7df318b2e5a9255324e61e314824418820c2),(64,p 0x7df318b2e5a924d120e61a314824418820c2)] ?_
  decide +kernel

theorem step4860 : Forces 16 158 11 [1,6,0,0,10,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x7df3d8b3e62925d728e612728f34618830c2),(1,p 0x7df3d8b3662925d524e612728f34618830c2),(2,p 0x7df3d8b3662925d524e610728f34518828c2),(2,p 0x3ec98c59729492688e73091c318818c2)] ?_
  decide +kernel

theorem step4861 : Forces 16 158 11 [1,6,0,0,0,4,10,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(328,p 0x7df3d8b3e7a9264b41c5a0c4d13c718838c2),(87,p 0x7df3d8b3662925cb41c520c4cf3c618830c2),(65,p 0x7df3d8b325a9254941c4a0c44d2c418820c2),(66,p 0x7df3d8b325a9254941c4a0c3cd2c418820c2),(349,p 0x7df358b2e5a9254941c4a0c3cd24418820c2),(197,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step4862 : Forces 16 158 11 [1,6,0,0,0,4,0,10,8,0,9,0,0,3,2] [] Required := by
  refine priced 164 [(7,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(1,p 0x7df3d8b3662922d482e51cc4cf34618830c2),(4,p 0x7df3d8b325a922d482649cc3cd34418820c2),(4,p 0x7df358b2e5a9229482649cc3cd24418820c2),(2,p 0xf98c61729491e39cc34924318818c2)] ?_
  decide +kernel

theorem step4863 : Forces 16 158 11 [1,6,0,0,0,4,0,0,8,10,9,0,0,3,2] [] Required := by
  refine priced 10008 [(100,p 0x7df3d8b1ec50f624cae59cc4cf34618830c2),(497,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(100,p 0x7df3d8b1ec50c624bae51cc44f34618830c2),(199,p 0x1f64c62c9a239cc2c924418820c2),(149,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4864 : Forces 16 158 11 [1,6,0,0,0,4,0,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 9999 [(29,p 0x7cf6b07b567cf524cb259cc4cf34618830c2),(9,p 0x7cf6b07b567cf524cae51cc44f34518828c2),(778,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(9,p 0x7cf6b07b566cc524baa49cc44d2c518828c2),(163,p 0x7cf6b07b5664c524ba649cc44b24418820c2),(10,p 0x7cf6b07b5664c524ba649cc3cb24418820c2)] ?_
  decide +kernel

theorem step10162 : Forces 16 158 12 [1,6,0,0,0,4,0,0,8,0,9,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10163 : Forces 16 158 12 [1,6,11,0,0,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 9998 [(171,p 0x1f3d8b3662925d524e62278c41862083102),(381,p 0x1f3d8b325a925d324e61e68a41842082102),(134,p 0x1f3d8b325a924d320e61e68841842082102),(114,p 0x1f3d8b325a924d120e61e68841842082102),(133,p 0x1f318b2e5a924d120e61e68841842082102),(1029,p 0xc630b94a4933c73986922106),(762,p 0xc63052944cf1ce61a2108)] ?_
  decide +kernel

theorem step10164 : Forces 16 158 12 [1,6,0,11,0,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 82 [(3,p 0x1f3d8b3e62925d728e626394834618830c2),(1,p 0x1f3d8b3a62925d528e622394834618830c2),(5,p 0x1f358b2e5a9255320e61e314824418820c2),(1,p 0xc630b94a4933c7398314a24318818c2)] ?_
  decide +kernel

theorem step10165 : Forces 16 158 12 [1,6,0,0,11,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 12 15 15 ?_
  decide +kernel

theorem step10166 : Forces 16 158 12 [1,6,0,0,0,4,11,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 12 15 15 ?_
  decide +kernel

theorem step10167 : Forces 16 158 12 [1,6,0,0,0,4,0,11,8,0,9,0,10,3,2] [] Required := by
  refine priced 9999 [(18,p 0x1f3d8b3e729231482e59cc4d13c618830c2),(399,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(309,p 0x1f3d8b325a922d482649cc3cd34418820c2),(254,p 0x1f358b2e5a9229482649cc3cd2c418820c2),(73,p 0x18c61729492239cc34924318818c2),(72,p 0x18c61729492239cc3491c318818c2),(73,p 0x18c61729491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step10168 : Forces 16 158 12 [1,6,0,0,0,4,0,0,8,11,9,0,10,3,2] [] Required := by
  refine priced 9999 [(256,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(385,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(128,p 0xc63099e39cc2c91c318818c2),(513,p 0x318c2239ce2c91c318818c2),(128,p 0x2239ce2c91c318818c2),(257,p 0x739c2108)] ?_
  decide +kernel

theorem step10169 : Forces 16 158 12 [1,6,0,0,0,4,0,0,8,0,9,11,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4865 : Forces 16 158 11 [1,6,0,0,0,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step10162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10163⟩, step10164⟩, step10165⟩, True.intro⟩, step10166⟩, step10167⟩, True.intro⟩, step10168⟩, True.intro⟩, step10169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1856 : Forces 16 158 10 [1,6,0,0,0,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step4857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4858⟩, step4859⟩, step4860⟩, True.intro⟩, step4861⟩, step4862⟩, True.intro⟩, step4863⟩, True.intro⟩, step4864⟩, step4865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1857 : Forces 16 158 10 [1,6,0,0,0,4,0,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(236,p 0xf9ed61f7cc524caa51cc4cf3c618830c2),(19,p 0xf9ed61f7cc524caa51cc4cf34618830c2),(236,p 0xf9ed61f7cc524baa51cc4cf34618830c2),(39,p 0xf9ed61d64b524aa649cc3cd2c418820c2),(492,p 0xf9ed61b64b524aa649cc3cd24418820c2),(19,p 0xf9ed6195ca524a9e39cc3cd24418820c2),(20,p 0xf9ed61954a52499e39cc3c91c318818c2),(20,p 0xf9ed61954a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step1858 : Forces 16 158 10 [1,6,0,0,0,4,0,0,8,0,0,0,9,3,2] [] Required := by
  refine priced 9999 [(357,p 0x7df7cc524bae51cc4cf34618830c2),(119,p 0x7df7cc524baa51cc44f34618830c2),(595,p 0x7db5cb524aa641cc3cd24418820c2),(239,p 0x65754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step850 : Forces 16 158 9 [1,6,0,0,0,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1850⟩, step1851⟩, step1852⟩, True.intro⟩, step1853⟩, step1854⟩, True.intro⟩, step1855⟩, step1856⟩, step1857⟩, step1858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step851 : Forces 16 158 9 [1,6,0,0,0,4,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(330,p 0x1f7df3d6a32bae51cc4cf34618830c2),(271,p 0x1f7df3d6a32baa51cc44f34618830c2),(420,p 0x1f7d92d6a2eaa641cc3cb24418820c2),(30,p 0x1f6572d6a2a9a239cc3491c318818c2),(30,p 0x1f6572d6a2a99e39cc3491c318818c2),(30,p 0x1f6572d6a2689e39cc3491c318818c2)] ?_
  decide +kernel

end Pure16L158
