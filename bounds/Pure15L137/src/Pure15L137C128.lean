import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11821 : Forces 15 137 12 [1,3,0,10,0,6,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step11822 : Forces 15 137 12 [1,3,11,10,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11823 : Forces 15 137 12 [1,3,0,10,11,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(500,p 0x75d39492ea94730939441c83c618830c2),(167,p 0x75d39492e992730839439c834618830c2),(250,p 0x3ab94a4954c839839ca24418820c2),(83,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21857 : Forces 15 137 13 [1,3,0,10,0,6,11,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21858 : Forces 15 137 13 [1,3,12,10,0,6,11,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21859 : Forces 15 137 13 [1,3,0,10,12,6,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step21860 : Forces 15 137 13 [1,3,0,10,0,6,11,12,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36402 : Forces 15 137 15 [1,3,0,10,0,6,11,0,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36403 : Forces 15 137 15 [1,3,14,10,0,6,11,0,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step36404 : Forces 15 137 15 [1,3,0,10,14,6,11,0,9,12,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40930 : Forces 15 137 17 [1,3,0,10,0,6,11,14,9,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40931 : Forces 15 137 17 [1,3,16,10,0,6,11,14,9,12,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1d2d6a1e3148)] ?_
  decide +kernel

theorem step42470 : Forces 15 137 19 [1,3,0,10,16,6,11,14,9,12,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42471 : Forces 15 137 19 [1,3,18,10,16,6,11,14,9,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42472 : Forces 15 137 19 [1,3,0,10,16,6,11,14,9,12,18,8,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step42190 : Forces 15 137 18 [1,3,0,10,16,6,11,14,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step42470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40932 : Forces 15 137 17 [1,3,0,10,16,6,11,14,9,12,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step42190
  decide +kernel

theorem step40933 : Forces 15 137 17 [1,3,0,10,0,6,11,14,9,12,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39159 : Forces 15 137 16 [1,3,0,10,0,6,11,14,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step40930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40931⟩, True.intro⟩, step40932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36405 : Forces 15 137 15 [1,3,0,10,0,6,11,14,9,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39159
  decide +kernel

theorem step36406 : Forces 15 137 15 [1,3,0,10,0,6,11,0,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31071 : Forces 15 137 14 [1,3,0,10,0,6,11,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36403⟩, True.intro⟩, step36404⟩, True.intro⟩, True.intro⟩, step36405⟩, True.intro⟩, True.intro⟩, step36406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21861 : Forces 15 137 13 [1,3,0,10,0,6,11,0,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31071
  decide +kernel

theorem step21862 : Forces 15 137 13 [1,3,0,10,0,6,11,0,9,0,12,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step11824 : Forces 15 137 12 [1,3,0,10,0,6,11,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21858⟩, True.intro⟩, step21859⟩, True.intro⟩, True.intro⟩, step21860⟩, True.intro⟩, step21861⟩, step21862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21863 : Forces 15 137 13 [1,3,0,10,0,6,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21864 : Forces 15 137 13 [1,3,12,10,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21865 : Forces 15 137 13 [1,3,0,10,12,6,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca48c520a94730939441c834618830c2),(513,p 0x1d5ca52452904c839839ca24418820c2),(256,p 0x5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step21866 : Forces 15 137 13 [1,3,0,10,0,6,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36407 : Forces 15 137 15 [1,3,0,10,0,6,0,11,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36408 : Forces 15 137 15 [1,3,14,10,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36409 : Forces 15 137 15 [1,3,0,10,14,6,0,11,9,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36410 : Forces 15 137 15 [1,3,0,10,0,6,14,11,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step36411 : Forces 15 137 15 [1,3,0,10,0,6,0,11,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31072 : Forces 15 137 14 [1,3,0,10,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36408⟩, True.intro⟩, step36409⟩, True.intro⟩, step36410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21867 : Forces 15 137 13 [1,3,0,10,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31072
  decide +kernel

theorem step21868 : Forces 15 137 13 [1,3,0,10,0,6,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11825 : Forces 15 137 12 [1,3,0,10,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21864⟩, True.intro⟩, step21865⟩, True.intro⟩, step21866⟩, True.intro⟩, True.intro⟩, step21867⟩, step21868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21869 : Forces 15 137 13 [1,3,0,10,0,6,0,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21870 : Forces 15 137 13 [1,3,12,10,0,6,0,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21871 : Forces 15 137 13 [1,3,0,10,12,6,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 10002 [(426,p 0x3a72d439692ea94730939441c83c618830c2),(106,p 0x3a72d431692ea92730839439c834618830c2),(213,p 0x3a72d431692ea92730839439c834518828c2),(106,p 0x3a72d42d692a992730739439c834518828c2)] ?_
  decide +kernel

theorem step36412 : Forces 15 137 15 [1,3,0,10,0,6,12,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36413 : Forces 15 137 15 [1,3,14,10,0,6,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36414 : Forces 15 137 15 [1,3,0,10,14,6,12,0,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step40934 : Forces 15 137 17 [1,3,0,10,0,6,12,14,9,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40935 : Forces 15 137 17 [1,3,16,10,0,6,12,14,9,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step40936 : Forces 15 137 17 [1,3,0,10,16,6,12,14,9,11,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 34 ?_
  decide +kernel

theorem step40937 : Forces 15 137 17 [1,3,0,10,0,6,12,14,9,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step39160 : Forces 15 137 16 [1,3,0,10,0,6,12,14,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40935⟩, True.intro⟩, step40936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36415 : Forces 15 137 15 [1,3,0,10,0,6,12,14,9,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39160
  decide +kernel

theorem step36416 : Forces 15 137 15 [1,3,0,10,0,6,12,0,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31073 : Forces 15 137 14 [1,3,0,10,0,6,12,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36413⟩, True.intro⟩, step36414⟩, True.intro⟩, True.intro⟩, step36415⟩, True.intro⟩, True.intro⟩, step36416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21872 : Forces 15 137 13 [1,3,0,10,0,6,12,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31073
  decide +kernel

theorem step36417 : Forces 15 137 15 [1,3,0,10,0,6,0,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36418 : Forces 15 137 15 [1,3,14,10,0,6,0,12,9,11,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36419 : Forces 15 137 15 [1,3,0,10,14,6,0,12,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36420 : Forces 15 137 15 [1,3,0,10,0,6,14,12,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36421 : Forces 15 137 15 [1,3,0,10,0,6,0,12,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31074 : Forces 15 137 14 [1,3,0,10,0,6,0,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36418⟩, True.intro⟩, step36419⟩, True.intro⟩, step36420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21873 : Forces 15 137 13 [1,3,0,10,0,6,0,12,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31074
  decide +kernel

theorem step21874 : Forces 15 137 13 [1,3,0,10,0,6,0,0,9,11,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step11826 : Forces 15 137 12 [1,3,0,10,0,6,0,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21870⟩, True.intro⟩, step21871⟩, True.intro⟩, step21872⟩, step21873⟩, True.intro⟩, True.intro⟩, step21874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11827 : Forces 15 137 12 [1,3,0,10,0,6,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 9998 [(93,p 0x3a729265528e626414834618830c2),(277,p 0x3a72925d524e622414834618830c2),(93,p 0x3a629255324e61e394824418820c2),(833,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5212 : Forces 15 137 11 [1,3,0,10,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11822⟩, True.intro⟩, step11823⟩, True.intro⟩, step11824⟩, step11825⟩, True.intro⟩, step11826⟩, step11827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5213 : Forces 15 137 11 [1,3,0,0,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0xeba72925d528e612729134618830c2),(666,p 0x19294a2678e73091c318818c2)] ?_
  decide +kernel

theorem step11828 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step11829 : Forces 15 137 12 [1,3,11,0,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21875 : Forces 15 137 13 [1,3,0,11,0,6,10,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21876 : Forces 15 137 13 [1,3,12,11,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21877 : Forces 15 137 13 [1,3,0,11,12,6,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step21878 : Forces 15 137 13 [1,3,0,11,0,6,10,12,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36422 : Forces 15 137 15 [1,3,0,11,0,6,10,0,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36423 : Forces 15 137 15 [1,3,14,11,0,6,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a5ad42d692a4a0e21061e3148),(953,p 0xe96b51325071e3148),(476,p 0x5ad64c841c314a),(1905,p 0x16b588420294a)] ?_
  decide +kernel

theorem step36424 : Forces 15 137 15 [1,3,0,11,14,6,10,0,9,12,0,8,5,2] [] Required := by
  refine priced 10003 [(377,p 0x1d396a1cb497290714830941442083c618830c2),(378,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(188,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step36425 : Forces 15 137 15 [1,3,0,11,0,6,10,14,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step36426 : Forces 15 137 15 [1,3,0,11,0,6,10,0,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31075 : Forces 15 137 14 [1,3,0,11,0,6,10,0,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36423⟩, True.intro⟩, step36424⟩, True.intro⟩, True.intro⟩, step36425⟩, True.intro⟩, True.intro⟩, step36426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21879 : Forces 15 137 13 [1,3,0,11,0,6,10,0,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31075
  decide +kernel

theorem step21880 : Forces 15 137 13 [1,3,0,11,0,6,10,0,9,0,12,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step11830 : Forces 15 137 12 [1,3,0,11,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21876⟩, True.intro⟩, step21877⟩, True.intro⟩, True.intro⟩, step21878⟩, True.intro⟩, step21879⟩, step21880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11831 : Forces 15 137 12 [1,3,0,0,11,6,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e529421081218c6)] ?_
  decide +kernel

theorem step11832 : Forces 15 137 12 [1,3,0,0,0,6,10,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(952,p 0x3ac96a48a520528e44f24418820c2),(477,p 0x1d5cb52452903cd24418820c2),(476,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step21881 : Forces 15 137 13 [1,3,0,0,0,6,10,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step21882 : Forces 15 137 13 [1,3,12,0,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36427 : Forces 15 137 15 [1,3,0,12,0,6,10,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36428 : Forces 15 137 15 [1,3,14,12,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a5ad42d692a4a0e21061e3148),(953,p 0xe96b51325071e3148),(476,p 0x5ad64c841c314a),(1905,p 0x16b588420294a)] ?_
  decide +kernel

theorem step36429 : Forces 15 137 15 [1,3,0,12,14,6,10,0,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36430 : Forces 15 137 15 [1,3,0,12,0,6,10,14,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac314a1c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step36431 : Forces 15 137 15 [1,3,0,12,0,6,10,0,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31076 : Forces 15 137 14 [1,3,0,12,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36428⟩, True.intro⟩, step36429⟩, True.intro⟩, True.intro⟩, step36430⟩, True.intro⟩, True.intro⟩, step36431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21883 : Forces 15 137 13 [1,3,0,12,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31076
  decide +kernel

theorem step21884 : Forces 15 137 13 [1,3,0,0,12,6,10,0,9,11,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step21885 : Forces 15 137 13 [1,3,0,0,0,6,10,12,9,11,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21886 : Forces 15 137 13 [1,3,0,0,0,6,10,0,9,11,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step11833 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21882⟩, step21883⟩, step21884⟩, True.intro⟩, True.intro⟩, step21885⟩, True.intro⟩, True.intro⟩, step21886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11834 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,0,11,8,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5214 : Forces 15 137 11 [1,3,0,0,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11829⟩, step11830⟩, step11831⟩, True.intro⟩, True.intro⟩, step11832⟩, True.intro⟩, step11833⟩, step11834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11835 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step11836 : Forces 15 137 12 [1,3,11,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21887 : Forces 15 137 13 [1,3,0,11,0,6,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21888 : Forces 15 137 13 [1,3,12,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21889 : Forces 15 137 13 [1,3,0,11,12,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca48c520a94730939441c834618830c2),(513,p 0x1d5ca52452904c839839ca24418820c2),(256,p 0x5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step21890 : Forces 15 137 13 [1,3,0,11,0,6,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36432 : Forces 15 137 15 [1,3,0,11,0,6,0,10,9,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36433 : Forces 15 137 15 [1,3,14,11,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36434 : Forces 15 137 15 [1,3,0,11,14,6,0,10,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step40938 : Forces 15 137 17 [1,3,0,11,0,6,14,10,9,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40939 : Forces 15 137 17 [1,3,16,11,0,6,14,10,9,12,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step40940 : Forces 15 137 17 [1,3,0,11,16,6,14,10,9,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step40941 : Forces 15 137 17 [1,3,0,11,0,6,14,10,9,12,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39161 : Forces 15 137 16 [1,3,0,11,0,6,14,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step40938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40939⟩, True.intro⟩, step40940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36435 : Forces 15 137 15 [1,3,0,11,0,6,14,10,9,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39161
  decide +kernel

theorem step36436 : Forces 15 137 15 [1,3,0,11,0,6,0,10,9,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31077 : Forces 15 137 14 [1,3,0,11,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36433⟩, True.intro⟩, step36434⟩, True.intro⟩, step36435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21891 : Forces 15 137 13 [1,3,0,11,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31077
  decide +kernel

theorem step21892 : Forces 15 137 13 [1,3,0,11,0,6,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11837 : Forces 15 137 12 [1,3,0,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21888⟩, True.intro⟩, step21889⟩, True.intro⟩, step21890⟩, True.intro⟩, True.intro⟩, step21891⟩, step21892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21893 : Forces 15 137 13 [1,3,0,0,11,6,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21894 : Forces 15 137 13 [1,3,12,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21895 : Forces 15 137 13 [1,3,0,12,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca48c520a94730939441c834618830c2),(513,p 0x1d5ca52452904c839839ca24418820c2),(256,p 0x5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step21896 : Forces 15 137 13 [1,3,0,0,11,6,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(126,p 0x1d74e5246290294714a31134618830c2),(314,p 0x1d74e5245a90294714a31134618830c2),(95,p 0x75d294914a40d24418820c2),(471,p 0x759294914a40d24418820c2),(126,p 0x32a94a4891c318818c2),(126,p 0x2ea94a4891c318818c2),(189,p 0xb94a5091c318818c2)] ?_
  decide +kernel

theorem step21897 : Forces 15 137 13 [1,3,0,0,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21898 : Forces 15 137 13 [1,3,0,0,11,6,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 10001 [(513,p 0x1d394918a41528e612729134618830c2),(256,p 0x17294914a41320e60e728d24418820c2),(513,p 0x54a52488e730b1c318818c2),(256,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step11838 : Forces 15 137 12 [1,3,0,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21894⟩, step21895⟩, True.intro⟩, True.intro⟩, step21896⟩, True.intro⟩, True.intro⟩, step21897⟩, step21898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11839 : Forces 15 137 12 [1,3,0,0,0,6,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(952,p 0x3ac96a48a520528e44f24418820c2),(477,p 0x1d5cb52452903cd24418820c2),(476,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step21899 : Forces 15 137 13 [1,3,0,0,0,6,0,10,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21900 : Forces 15 137 13 [1,3,12,0,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36437 : Forces 15 137 15 [1,3,0,12,0,6,0,10,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36438 : Forces 15 137 15 [1,3,14,12,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step36439 : Forces 15 137 15 [1,3,0,12,14,6,0,10,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36440 : Forces 15 137 15 [1,3,0,12,0,6,14,10,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36441 : Forces 15 137 15 [1,3,0,12,0,6,0,10,9,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31078 : Forces 15 137 14 [1,3,0,12,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36438⟩, True.intro⟩, step36439⟩, True.intro⟩, step36440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21901 : Forces 15 137 13 [1,3,0,12,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31078
  decide +kernel

theorem step21902 : Forces 15 137 13 [1,3,0,0,12,6,0,10,9,11,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21903 : Forces 15 137 13 [1,3,0,0,0,6,12,10,9,11,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21904 : Forces 15 137 13 [1,3,0,0,0,6,0,10,9,11,12,8,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step11840 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21900⟩, step21901⟩, step21902⟩, True.intro⟩, step21903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11841 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step5215 : Forces 15 137 11 [1,3,0,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11836⟩, step11837⟩, step11838⟩, True.intro⟩, step11839⟩, True.intro⟩, True.intro⟩, step11840⟩, step11841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11842 : Forces 15 137 12 [1,3,0,0,0,6,0,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa49cc44f34518828c2),(2,p 0xe96b50b5a4aa641cc3cd24418820c2),(2,p 0xb5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11843 : Forces 15 137 12 [1,3,11,0,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21905 : Forces 15 137 13 [1,3,0,11,0,6,0,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21906 : Forces 15 137 13 [1,3,12,11,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21907 : Forces 15 137 13 [1,3,0,11,12,6,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 9997 [(625,p 0x3a72d439692ea94730939441c834618830c2),(156,p 0x3a72d435692aa92730839439c834618830c2),(156,p 0xb5ac89e39cc24318818c2)] ?_
  decide +kernel

theorem step36442 : Forces 15 137 15 [1,3,0,11,0,6,12,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36443 : Forces 15 137 15 [1,3,14,11,0,6,12,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36444 : Forces 15 137 15 [1,3,0,11,14,6,12,0,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40942 : Forces 15 137 17 [1,3,0,11,0,6,12,14,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40943 : Forces 15 137 17 [1,3,16,11,0,6,12,14,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40944 : Forces 15 137 17 [1,3,0,11,16,6,12,14,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step40945 : Forces 15 137 17 [1,3,0,11,0,6,12,14,9,10,16,8,5,2] [] Required := by
  refine collision 5 9 9 14 41 ?_
  decide +kernel

theorem step39162 : Forces 15 137 16 [1,3,0,11,0,6,12,14,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40943⟩, True.intro⟩, step40944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36445 : Forces 15 137 15 [1,3,0,11,0,6,12,14,9,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39162
  decide +kernel

theorem step36446 : Forces 15 137 15 [1,3,0,11,0,6,12,0,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31079 : Forces 15 137 14 [1,3,0,11,0,6,12,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36443⟩, True.intro⟩, step36444⟩, True.intro⟩, True.intro⟩, step36445⟩, True.intro⟩, True.intro⟩, step36446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21908 : Forces 15 137 13 [1,3,0,11,0,6,12,0,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31079
  decide +kernel

theorem step36447 : Forces 15 137 15 [1,3,0,11,0,6,0,12,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36448 : Forces 15 137 15 [1,3,14,11,0,6,0,12,9,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36449 : Forces 15 137 15 [1,3,0,11,14,6,0,12,9,10,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step40946 : Forces 15 137 17 [1,3,0,11,0,6,14,12,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40947 : Forces 15 137 17 [1,3,16,11,0,6,14,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step42191 : Forces 15 137 18 [1,3,0,11,16,6,14,12,9,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42192 : Forces 15 137 18 [1,3,17,11,16,6,14,12,9,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step42193 : Forces 15 137 18 [1,3,0,11,16,6,14,12,9,10,17,8,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step40948 : Forces 15 137 17 [1,3,0,11,16,6,14,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40949 : Forces 15 137 17 [1,3,0,11,0,6,14,12,9,10,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39163 : Forces 15 137 16 [1,3,0,11,0,6,14,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40947⟩, True.intro⟩, step40948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36450 : Forces 15 137 15 [1,3,0,11,0,6,14,12,9,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39163
  decide +kernel

theorem step36451 : Forces 15 137 15 [1,3,0,11,0,6,0,12,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31080 : Forces 15 137 14 [1,3,0,11,0,6,0,12,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36448⟩, True.intro⟩, step36449⟩, True.intro⟩, step36450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21909 : Forces 15 137 13 [1,3,0,11,0,6,0,12,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31080
  decide +kernel

theorem step21910 : Forces 15 137 13 [1,3,0,11,0,6,0,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11844 : Forces 15 137 12 [1,3,0,11,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21906⟩, True.intro⟩, step21907⟩, True.intro⟩, step21908⟩, step21909⟩, True.intro⟩, True.intro⟩, step21910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11845 : Forces 15 137 12 [1,3,0,0,11,6,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step21911 : Forces 15 137 13 [1,3,0,0,0,6,11,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step21912 : Forces 15 137 13 [1,3,12,0,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36452 : Forces 15 137 15 [1,3,0,12,0,6,11,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36453 : Forces 15 137 15 [1,3,14,12,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step36454 : Forces 15 137 15 [1,3,0,12,14,6,11,0,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40950 : Forces 15 137 17 [1,3,0,12,0,6,11,14,9,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40951 : Forces 15 137 17 [1,3,16,12,0,6,11,14,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40952 : Forces 15 137 17 [1,3,0,12,16,6,11,14,9,10,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step40953 : Forces 15 137 17 [1,3,0,12,0,6,11,14,9,10,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39164 : Forces 15 137 16 [1,3,0,12,0,6,11,14,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40951⟩, True.intro⟩, step40952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36455 : Forces 15 137 15 [1,3,0,12,0,6,11,14,9,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39164
  decide +kernel

theorem step36456 : Forces 15 137 15 [1,3,0,12,0,6,11,0,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31081 : Forces 15 137 14 [1,3,0,12,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36453⟩, True.intro⟩, step36454⟩, True.intro⟩, True.intro⟩, step36455⟩, True.intro⟩, True.intro⟩, step36456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21913 : Forces 15 137 13 [1,3,0,12,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31081
  decide +kernel

theorem step21914 : Forces 15 137 13 [1,3,0,0,12,6,11,0,9,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step21915 : Forces 15 137 13 [1,3,0,0,0,6,11,12,9,10,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21916 : Forces 15 137 13 [1,3,0,0,0,6,11,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step11846 : Forces 15 137 12 [1,3,0,0,0,6,11,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21912⟩, step21913⟩, step21914⟩, True.intro⟩, True.intro⟩, step21915⟩, True.intro⟩, True.intro⟩, step21916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21917 : Forces 15 137 13 [1,3,0,0,0,6,0,11,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21918 : Forces 15 137 13 [1,3,12,0,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36457 : Forces 15 137 15 [1,3,0,12,0,6,0,11,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36458 : Forces 15 137 15 [1,3,14,12,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step36459 : Forces 15 137 15 [1,3,0,12,14,6,0,11,9,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36460 : Forces 15 137 15 [1,3,0,12,0,6,14,11,9,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step36461 : Forces 15 137 15 [1,3,0,12,0,6,0,11,9,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31082 : Forces 15 137 14 [1,3,0,12,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36458⟩, True.intro⟩, step36459⟩, True.intro⟩, step36460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21919 : Forces 15 137 13 [1,3,0,12,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31082
  decide +kernel

theorem step21920 : Forces 15 137 13 [1,3,0,0,12,6,0,11,9,10,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21921 : Forces 15 137 13 [1,3,0,0,0,6,12,11,9,10,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21922 : Forces 15 137 13 [1,3,0,0,0,6,0,11,9,10,12,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11847 : Forces 15 137 12 [1,3,0,0,0,6,0,11,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21918⟩, step21919⟩, step21920⟩, True.intro⟩, step21921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11848 : Forces 15 137 12 [1,3,0,0,0,6,0,0,9,10,11,8,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step5216 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step11842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11843⟩, step11844⟩, step11845⟩, True.intro⟩, step11846⟩, step11847⟩, True.intro⟩, True.intro⟩, step11848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5217 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

end Pure15L137
