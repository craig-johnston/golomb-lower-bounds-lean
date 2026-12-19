import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4091 : Forces 14 118 8 [1,4,0,0,0,0,6,3,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d2814939344f34518828c2),(2,p 0x6db6d529281293913cd24418820c2),(2,p 0x36daa992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4092 : Forces 14 118 8 [1,4,7,0,0,0,6,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(331,p 0x36db6b94940a49c9a268a41852082902),(56,p 0x36db6b94940a49c8a268a41852082902),(276,p 0x36db6b94940a49c8a258a41852082902),(331,p 0x36db6a94940a49c8a258841842082102),(56,p 0x36db6a94940949c89e58841842082102),(331,p 0x36daea94940949c89e58841842082102),(111,p 0xdb6ba64a5025271e6962106),(276,p 0x1b6d54c94a079a2108),(110,p 0x1b6d54c94a07962108),(111,p 0x1b5ca528294a)] ?_
  decide +kernel

theorem step4093 : Forces 14 118 8 [1,4,0,7,0,0,6,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(662,p 0x36db6c96940a49c9a241482c518828c2),(73,p 0x36db6b94940949c99e39482c418820c2),(294,p 0x36db6a94940949c89e314824418820c2),(74,p 0x36daea94940949c89a314824418820c2),(147,p 0x36daea94940949c896294824418820c2),(74,p 0x36daea92940949c896294824418820c2),(588,p 0x325ad6)] ?_
  decide +kernel

theorem step4094 : Forces 14 118 8 [1,4,0,0,7,0,6,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0x36db6c96940a49c990628f2c518828c2),(271,p 0x36db6b94940a49c990628f2c518828c2),(270,p 0x36db6b94940a49c990628d2c518828c2),(270,p 0x36db6b94940a49c890628b2c418820c2),(270,p 0x36daea92940949c88e628b1c318818c2),(811,p 0x365ad6)] ?_
  decide +kernel

theorem step4095 : Forces 14 118 8 [1,4,0,0,0,7,6,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(132,p 0x36db6d9a940d49c6a4c5d544818840c2),(66,p 0x36db6d9a940d49c5a4c55344818840c2),(891,p 0x1b6db54a4a04a4e3cd24418820c2),(363,p 0xdb6aa64a503491c318818c2),(281,p 0x6b18)] ?_
  decide +kernel

theorem step4096 : Forces 14 118 8 [1,4,0,0,0,0,6,3,7,0,0,0,2] [] Required := by
  refine priced 10002 [(682,p 0x36db66a922d4816a3934d12c518828c2),(227,p 0x1b6d7294914a4133cb24418820c2),(227,p 0xdb6b94a48f34b24418820c2),(228,p 0x36d94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step4097 : Forces 14 118 8 [1,4,0,0,0,0,6,3,0,7,0,0,2] [] Required := by
  refine priced 10003 [(65,p 0x36d9ab51b2d281693934512c518828c2),(325,p 0x36d9ab517292814939144f2c518828c2),(259,p 0x36d9ab517292814939144f2c418820c2),(455,p 0x36d9ab517292814939144b24418820c2),(325,p 0x36d9ab515292814939144b24418820c2),(65,p 0x1b2d6b162108)] ?_
  decide +kernel

theorem step4098 : Forces 14 118 8 [1,4,0,0,0,0,6,3,0,0,7,0,2] [] Required := by
  refine priced 10001 [(251,p 0x366b166db31281693934512c518828c2),(51,p 0x366b166d72d2814939344f2c518828c2),(251,p 0x366b166d72d2814939344d2c518828c2),(502,p 0x366b166d5292812939144b24418820c2),(503,p 0x366b165d3252812939134b24318818c2),(452,p 0x358c162108)] ?_
  decide +kernel

theorem step4099 : Forces 14 118 8 [1,4,0,0,0,0,6,3,0,0,0,7,2] [] Required := by
  refine collision 6 8 11 13 9 ?_
  decide +kernel

theorem step1846 : Forces 14 118 7 [1,4,0,0,0,0,6,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step4091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4092⟩, step4093⟩, step4094⟩, step4095⟩, True.intro⟩, True.intro⟩, step4096⟩, step4097⟩, step4098⟩, step4099⟩, True.intro⟩
  decide +kernel

theorem step1847 : Forces 14 118 7 [1,4,0,0,0,0,0,3,6,0,0,0,2] [] Required := by
  refine priced 10001 [(283,p 0x6db6cd5246a905d54d134618830c2),(202,p 0x6db6cd5246a905534d134618830c2),(121,p 0x6db6cd5246a905534cf34518828c2),(283,p 0x6db5ca52452904d134b24418820c2),(20,p 0xdb652944cd2c91c318818c2),(404,p 0xdb6529444d2c91c318818c2),(41,p 0xd96b5863182108)] ?_
  decide +kernel

theorem step4100 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,6,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a365a5055344f34518828c2),(2,p 0x6db356a2a52504d13cd24418820c2),(2,p 0x1b356b264a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4101 : Forces 14 118 8 [1,4,7,0,0,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 10001 [(114,p 0x36d9ab51b35282a9a268c41852082902),(795,p 0x36d9ab5172d282a9a268a41852082902),(341,p 0x36d9ab51529282289a58841842082102),(227,p 0x6cb5ac79a294a),(228,p 0xd63079a294a),(227,p 0x358c1a294a),(568,p 0xc630318c)] ?_
  decide +kernel

theorem step4102 : Forces 14 118 8 [1,4,0,7,0,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab51b2d282a9a2394834518828c2),(1,p 0x36d9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step9709 : Forces 14 118 9 [1,4,0,0,7,0,0,3,0,6,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a990628f34518828c2),(2,p 0x36d9ab51529282688e628d24418820c2),(2,p 0xd9ab59325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step9710 : Forces 14 118 9 [1,4,8,0,7,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 80 [(2,p 0x1b6cd5a8d9a941754931478c41862083102),(6,p 0x1b6cd5a8b96941544831468a41852082902),(3,p 0x6cb5ac89a318a),(3,p 0x6cb5ac318c),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step9711 : Forces 14 118 9 [1,4,0,8,7,0,0,3,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d9694154c8314398834518828c2),(1,p 0x1b6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step9712 : Forces 14 118 9 [1,4,0,0,7,8,0,3,0,6,0,0,2] [] Required := by
  refine priced 10003 [(330,p 0x1b6cd5a8d9a941728e612729134618830c2),(439,p 0x1b6cd5a8b96941320e610728d2c418820c2),(330,p 0x1b6cd5a8a94941320e610728d2c418820c2),(220,p 0x365ad61c318818c2)] ?_
  decide +kernel

theorem step9713 : Forces 14 118 9 [1,4,0,0,7,0,8,3,0,6,0,0,2] [] Required := by
  refine priced 10003 [(113,p 0x1b6cd5a8d98940b49ca9262913c618830c2),(413,p 0x1b6cd5a8b96940a49c890628f2c518828c2),(151,p 0x1b6cd5a8b96940a49c890628d2c518828c2),(150,p 0x1b6cd5a8b96940a49c890628b2c418820c2),(150,p 0x1b6cd5a8a94940a49c890628b2c418820c2),(339,p 0x1b6cd5a8a94940949c890628b24318818c2)] ?_
  decide +kernel

theorem step9714 : Forces 14 118 9 [1,4,0,0,7,0,0,3,8,6,0,0,2] [] Required := by
  refine priced 10002 [(80,p 0x1b6cd5a86ad235682a992628f34618830c2),(16,p 0x1b6cd5a86ad22d682a992628f34618830c2),(605,p 0x1b6cd5a86ad22d682a990628f34518828c2),(127,p 0xdb66ad431692698e628d2c418820c2),(159,p 0xdb662d42d692698e628b24418820c2),(32,p 0x1b356b2678c628b24418820c2),(255,p 0x1b356b2278c62891c318818c2),(1401,p 0x6318)] ?_
  decide +kernel

theorem step9715 : Forces 14 118 9 [1,4,0,0,7,0,0,3,0,6,8,0,2] [] Required := by
  refine priced 10002 [(143,p 0x1b358b1ac51b35282ea92629134518828c2),(857,p 0x1b358b1ac5172d282a890628d2c518828c2),(286,p 0x1b358b1ac51525282288c628b1c318818c2),(1000,p 0xc630318c)] ?_
  decide +kernel

theorem step18816 : Forces 14 118 10 [1,4,0,0,7,0,0,3,0,6,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step18817 : Forces 14 118 10 [1,4,9,0,7,0,0,3,0,6,0,8,2] [] Required := by
  refine priced 10002 [(128,p 0x6cd5a8d9a94154c831468c41852082902),(962,p 0x6cd5a8b96941544831468a41852082902),(64,p 0x6cb5a899294113463142108),(513,p 0x16b5894a489a318a),(961,p 0x318c)] ?_
  decide +kernel

theorem step18818 : Forces 14 118 10 [1,4,0,9,7,0,0,3,0,6,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d9694154c8314418834518828c2),(1,p 0x6cd5a8a949413446314318824418820c2)] ?_
  decide +kernel

theorem step18819 : Forces 14 118 10 [1,4,0,0,7,9,0,3,0,6,0,8,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d9a941728e612729134618830c2),(285,p 0x6cd5a8b96941320e610728d2c418820c2),(572,p 0x6cd5a8b94941320e610728d2c418820c2),(571,p 0x18c6)] ?_
  decide +kernel

theorem step18820 : Forces 14 118 10 [1,4,0,0,7,0,9,3,0,6,0,8,2] [] Required := by
  refine priced 10002 [(82,p 0x6cd5a8d9a940b49ca9462913c618830c2),(246,p 0x6cd5a8d96940a49c990628f2c518828c2),(574,p 0x6cd5a8b94940a49c890628d2c518828c2),(328,p 0x6cd5a8a94940949c890628b24318818c2),(81,p 0x366ad45494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step18821 : Forces 14 118 10 [1,4,0,0,7,0,0,3,9,6,0,8,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a86ad235682a99262913c618830c2),(463,p 0x6cd5a86ad235682a992628f34518828c2),(370,p 0x356b2268c628b1c318818c2),(556,p 0x739c18c6)] ?_
  decide +kernel

theorem step18822 : Forces 14 118 10 [1,4,0,0,7,0,0,3,0,6,9,8,2] [] Required := by
  refine priced 7 [(1,p 0x172d2826890628d2c418820c2)] ?_
  decide +kernel

theorem step9716 : Forces 14 118 9 [1,4,0,0,7,0,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step18816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18817⟩, step18818⟩, True.intro⟩, step18819⟩, step18820⟩, True.intro⟩, step18821⟩, True.intro⟩, step18822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4103 : Forces 14 118 8 [1,4,0,0,7,0,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step9709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9710⟩, step9711⟩, True.intro⟩, step9712⟩, step9713⟩, True.intro⟩, step9714⟩, True.intro⟩, step9715⟩, step9716⟩, True.intro⟩
  decide +kernel

theorem step9717 : Forces 14 118 9 [1,4,0,0,0,7,0,3,0,6,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a49cc44f34518828c2),(2,p 0x36d9ab51529282641cc3cd24418820c2),(2,p 0xd9ab59325282239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18823 : Forces 14 118 10 [1,4,8,0,0,7,0,3,0,6,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e62278c41852082902),(2,p 0x1b6cd5a8a94941320e61e68841842082102),(2,p 0x6cd5ac99294111ce61a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step18824 : Forces 14 118 10 [1,4,8,9,0,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a9273111ca40c51852882942),(1,p 0x1b6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step18825 : Forces 14 118 10 [1,4,8,0,9,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 10000 [(417,p 0xdb66ad46cd4a0a94730939488c41862083102),(416,p 0xdb66ad45cb4a0a92730839468c41852082902),(834,p 0x6cb5ac39ce),(833,p 0x365ad6)] ?_
  decide +kernel

theorem step18826 : Forces 14 118 10 [1,4,8,0,0,7,9,3,0,6,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step18827 : Forces 14 118 10 [1,4,8,0,0,7,0,3,9,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step18828 : Forces 14 118 10 [1,4,8,0,0,7,0,3,0,6,9,0,2] [] Required := by
  refine priced 10000 [(169,p 0xd9ac58d628d9a941524e62268c41862083102),(122,p 0xd9ac58d628b96941524e62268c41852082902),(353,p 0xd9ac58d628b96941320e62268c41852082902),(123,p 0xd9ac58d628b96941320e62268a41842082102),(337,p 0xd9ac58d628a94941120e61a58841842082102),(675,p 0x6cd62ca92941120e61a2108)] ?_
  decide +kernel

theorem step35499 : Forces 14 118 11 [1,4,8,0,0,7,0,3,0,6,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step35500 : Forces 14 118 11 [1,4,8,10,0,7,0,3,0,6,0,9,2] [] Required := by
  refine priced 10002 [(392,p 0x366ad46cb4a0a9473111ca40c51862883142),(196,p 0x6cd5a8b94941320e61e3148),(588,p 0x6cd5a8a94941320e61e3148),(197,p 0x6cd5a8a94941120e61e3148)] ?_
  decide +kernel

theorem step35501 : Forces 14 118 11 [1,4,8,0,10,7,0,3,0,6,0,9,2] [] Required := by
  refine priced 9997 [(357,p 0x366ad46cd4a0b94730939488c41862083102),(714,p 0x366ad45ca4a0990730839468a41842082102),(358,p 0x5ad6)] ?_
  decide +kernel

theorem step35502 : Forces 14 118 11 [1,4,8,0,0,7,10,3,0,6,0,9,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35503 : Forces 14 118 11 [1,4,8,0,0,7,0,3,10,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step35504 : Forces 14 118 11 [1,4,8,0,0,7,0,3,0,6,10,9,2] [] Required := by
  refine priced 10002 [(1111,p 0xb96941320e62268841842082102),(556,p 0xa94941120e61a68841842082102)] ?_
  decide +kernel

theorem step18829 : Forces 14 118 10 [1,4,8,0,0,7,0,3,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step35499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35500⟩, step35501⟩, True.intro⟩, step35502⟩, True.intro⟩, step35503⟩, True.intro⟩, step35504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9718 : Forces 14 118 9 [1,4,8,0,0,7,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step18823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18824⟩, step18825⟩, True.intro⟩, step18826⟩, True.intro⟩, step18827⟩, True.intro⟩, step18828⟩, step18829⟩, True.intro⟩
  decide +kernel

theorem step9719 : Forces 14 118 9 [1,4,0,8,0,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a8d96941524e622394834518828c2),(1,p 0x1b6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9720 : Forces 14 118 9 [1,4,0,0,8,7,0,3,0,6,0,0,2] [] Required := by
  refine priced 10003 [(330,p 0x1b6cd5a8d9a941728e612729134618830c2),(439,p 0x1b6cd5a8b96941320e610728d2c418820c2),(330,p 0x1b6cd5a8a94941320e610728d2c418820c2),(220,p 0x365ad61c318818c2)] ?_
  decide +kernel

theorem step9721 : Forces 14 118 9 [1,4,0,0,0,7,8,3,0,6,0,0,2] [] Required := by
  refine priced 5003 [(52,p 0x1b6cd5a8d9a940d49c6a4c6d544818840c2),(12,p 0x1b6cd5a8d9a940d49c5a4c55344818840c2),(22,p 0x1b6cd5a8d9a940d49c5a4c55134518828c2),(12,p 0x1b6cd5a8d9a940b49c5a4c55134518828c2),(507,p 0xdb66ad454a4a04a4e3cd24418820c2),(156,p 0x6cb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step9722 : Forces 14 118 9 [1,4,0,0,0,7,0,3,8,6,0,0,2] [] Required := by
  refine priced 10004 [(671,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(30,p 0x1b6cd5a86ad235682a49cc34d2c418820c2),(153,p 0xdb662d42d692a49cc34b24418820c2),(823,p 0xd63018c6)] ?_
  decide +kernel

theorem step9723 : Forces 14 118 9 [1,4,0,0,0,7,0,3,0,6,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b358b1ac5172d282641cc44d2c418820c2)] ?_
  decide +kernel

theorem step18830 : Forces 14 118 10 [1,4,0,0,0,7,0,3,0,6,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step67449 : Forces 14 118 12 [1,4,9,0,0,7,0,3,0,6,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step67450 : Forces 14 118 12 [1,4,9,11,0,7,0,3,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab51529282641cc3c62902946),(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step113945 : Forces 14 118 13 [1,4,9,0,11,7,0,3,0,6,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step113946 : Forces 14 118 13 [1,4,9,12,11,7,0,3,0,6,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step113947 : Forces 14 118 13 [1,4,9,0,11,7,12,3,0,6,0,8,2] [] Required := by
  refine priced 10000 [(1579,p 0x6cd5a8a94940949c68841842082102),(526,p 0x5ad654a4a02108)] ?_
  decide +kernel

theorem step113948 : Forces 14 118 13 [1,4,9,0,11,7,0,3,12,6,0,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step113949 : Forces 14 118 13 [1,4,9,0,11,7,0,3,0,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step67451 : Forces 14 118 12 [1,4,9,0,11,7,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step113945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113946⟩, True.intro⟩, True.intro⟩, step113947⟩, True.intro⟩, step113948⟩, True.intro⟩, step113949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67452 : Forces 14 118 12 [1,4,9,0,0,7,11,3,0,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step67453 : Forces 14 118 12 [1,4,9,0,0,7,0,3,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step67454 : Forces 14 118 12 [1,4,9,0,0,7,0,3,0,6,11,8,2] [] Required := by
  refine priced 10000 [(556,p 0xb96941320e61e68841842082102),(555,p 0xa94941320e61e68841842082102),(556,p 0xa94941120e61a58841842082102),(277,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step35505 : Forces 14 118 11 [1,4,9,0,0,7,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step67449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67450⟩, step67451⟩, True.intro⟩, step67452⟩, True.intro⟩, step67453⟩, True.intro⟩, step67454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18831 : Forces 14 118 10 [1,4,9,0,0,7,0,3,0,6,0,8,2] [] Required := by
  refine advance 11 13 ?_ step35505
  decide +kernel

theorem step18832 : Forces 14 118 10 [1,4,0,9,0,7,0,3,0,6,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96941524e622414834518828c2),(1,p 0x6cd5a8a94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step18833 : Forces 14 118 10 [1,4,0,0,9,7,0,3,0,6,0,8,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d9a941728e612729134618830c2),(285,p 0x6cd5a8b96941320e610728d2c418820c2),(572,p 0x6cd5a8b94941320e610728d2c418820c2),(571,p 0x18c6)] ?_
  decide +kernel

theorem step18834 : Forces 14 118 10 [1,4,0,0,0,7,9,3,0,6,0,8,2] [] Required := by
  refine priced 9997 [(26,p 0x6cd5a8d9a940d49c6a4c5d344818840c2),(131,p 0x6cd5a8d9a940b49c5a4c55344818840c2),(263,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(814,p 0x366ad454a4a04a4e3cd24418820c2),(236,p 0x1b2d6a2a4a503c91c318818c2)] ?_
  decide +kernel

theorem step18835 : Forces 14 118 10 [1,4,0,0,0,7,0,3,9,6,0,8,2] [] Required := by
  refine priced 9998 [(545,p 0x6cd5a86ad235682e51cc4cf34618830c2),(182,p 0x6cd5a86ad235682a51cc4cd34518828c2),(182,p 0x1b2d6a2641cc34924418820c2),(546,p 0x18c6)] ?_
  decide +kernel

theorem step18836 : Forces 14 118 10 [1,4,0,0,0,7,0,3,0,6,9,8,2] [] Required := by
  refine priced 10001 [(83,p 0x1b35282649cc44d34618830c2),(334,p 0x1729282649cc44d24418820c2),(1000,p 0x1729282241cc3cd24418820c2),(333,p 0x1729282241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step9724 : Forces 14 118 9 [1,4,0,0,0,7,0,3,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step18830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18831⟩, step18832⟩, step18833⟩, True.intro⟩, step18834⟩, True.intro⟩, step18835⟩, True.intro⟩, step18836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4104 : Forces 14 118 8 [1,4,0,0,0,7,0,3,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step9717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9718⟩, step9719⟩, step9720⟩, True.intro⟩, step9721⟩, True.intro⟩, step9722⟩, True.intro⟩, step9723⟩, step9724⟩, True.intro⟩
  decide +kernel

theorem step4105 : Forces 14 118 8 [1,4,0,0,0,0,7,3,0,6,0,0,2] [] Required := by
  refine priced 10003 [(65,p 0x36d9ab51b2d281693934512c518828c2),(325,p 0x36d9ab517292814939144f2c518828c2),(259,p 0x36d9ab517292814939144f2c418820c2),(455,p 0x36d9ab517292814939144b24418820c2),(325,p 0x36d9ab515292814939144b24418820c2),(65,p 0x1b2d6b162108)] ?_
  decide +kernel

theorem step4106 : Forces 14 118 8 [1,4,0,0,0,0,0,3,7,6,0,0,2] [] Required := by
  refine priced 10003 [(80,p 0x36d9ab50d5a46ad05534cf34618830c2),(16,p 0x36d9ab50d5a45ad05534cf34618830c2),(605,p 0x36d9ab50d5a45ad055344f34518828c2),(127,p 0x1b6cd5a862d24d33cd2c418820c2),(159,p 0x1b6cc5a85ad24d33cb24418820c2),(32,p 0x366ad64cf34b24418820c2),(255,p 0x366ad644f3491c318818c2),(1401,p 0x6318)] ?_
  decide +kernel

theorem step4107 : Forces 14 118 8 [1,4,0,0,0,0,0,3,0,6,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x366b16358a2e5a504d144d2c418820c2)] ?_
  decide +kernel

end Pure14L118
