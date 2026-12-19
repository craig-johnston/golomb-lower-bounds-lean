import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7239 : Forces 13 101 7 [1,0,0,3,0,0,0,0,4,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

theorem step7240 : Forces 13 101 7 [1,6,0,3,0,0,0,0,4,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7241 : Forces 13 101 7 [1,0,6,3,0,0,0,0,4,0,5,2] [] Required := by
  refine priced 10000 [(227,p 0x64c524cae9a241481ca3162882),(228,p 0x64c5249a689e314814a3122082),(681,p 0x64c5249a689a314814a3122082),(228,p 0x64b5249a689a314814a3122082),(227,p 0x64a5249a289a314814a3122082),(227,p 0x89e318c)] ?_
  decide +kernel

theorem step7242 : Forces 13 101 7 [1,0,0,3,6,0,0,0,4,0,5,2] [] Required := by
  refine priced 10001 [(357,p 0x64c524cae99062873106962882),(134,p 0x64c524caa98e62873106962882),(357,p 0x64c524ca698e62873106962882),(134,p 0x64c524ca678e62873105962882),(45,p 0x64c524aa678e62873105922082),(937,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step35185 : Forces 13 101 9 [1,0,0,3,0,6,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step134821 : Forces 13 101 11 [1,8,0,3,0,6,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134822 : Forces 13 101 11 [1,8,10,3,0,6,0,0,4,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x1931492e992730f1ca40c51852882942),(666,p 0x64c524aa641cc3462902946),(667,p 0x2239ce)] ?_
  decide +kernel

theorem step211190 : Forces 13 101 12 [1,8,0,3,10,6,0,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211191 : Forces 13 101 12 [1,8,11,3,10,6,0,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step211192 : Forces 13 101 12 [1,8,0,3,10,6,11,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step211193 : Forces 13 101 12 [1,8,0,3,10,6,0,11,4,0,5,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520c96730939449c834618830c2),(1,p 0xc98a48c520992730839439c834518828c2),(2,p 0xc98a48c520992730739439c834518828c2),(1,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step211194 : Forces 13 101 12 [1,8,0,3,10,6,0,0,4,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step134823 : Forces 13 101 11 [1,8,0,3,10,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step211190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211192⟩, step211193⟩, True.intro⟩, step211194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134824 : Forces 13 101 11 [1,8,0,3,0,6,10,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step211195 : Forces 13 101 12 [1,8,0,3,0,6,0,10,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211196 : Forces 13 101 12 [1,8,11,3,0,6,0,10,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211197 : Forces 13 101 12 [1,8,0,3,11,6,0,10,4,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step211198 : Forces 13 101 12 [1,8,0,3,0,6,11,10,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step211199 : Forces 13 101 12 [1,8,0,3,0,6,0,10,4,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134825 : Forces 13 101 11 [1,8,0,3,0,6,0,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step211195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211196⟩, True.intro⟩, step211197⟩, True.intro⟩, step211198⟩, True.intro⟩, True.intro⟩, step211199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134826 : Forces 13 101 11 [1,8,0,3,0,6,0,0,4,10,5,2] [] Required := by
  refine priced 9999 [(508,p 0x65320e61e39482c418820c2),(678,p 0x5d320e61e394824418820c2),(339,p 0x4d11ce61e314824418820c2),(170,p 0x89e39cc34629020c6)] ?_
  decide +kernel

theorem step74976 : Forces 13 101 10 [1,8,0,3,0,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step134821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134822⟩, True.intro⟩, step134823⟩, True.intro⟩, step134824⟩, step134825⟩, True.intro⟩, step134826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35186 : Forces 13 101 9 [1,8,0,3,0,6,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74976
  decide +kernel

theorem step35187 : Forces 13 101 9 [1,0,8,3,0,6,0,0,4,0,5,2] [] Required := by
  refine priced 10000 [(577,p 0x32629255324e61e314818a3122082),(192,p 0x32629255320e61e314818a3122082),(193,p 0x3262924d320e61e314818a3122082),(384,p 0x3262924d320e61e314814a3122082),(192,p 0x3262924d320e61a314814a3122082),(193,p 0x4cf1ce60e1882)] ?_
  decide +kernel

theorem step35188 : Forces 13 101 9 [1,0,0,3,8,6,0,0,4,0,5,2] [] Required := by
  refine priced 9997 [(175,p 0x32629265928e612728939079a3082),(702,p 0x3262925d324e61072873906962882),(351,p 0xc98a4933c739848a1082)] ?_
  decide +kernel

theorem step35189 : Forces 13 101 9 [1,0,0,3,0,6,8,0,4,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step35190 : Forces 13 101 9 [1,0,0,3,0,6,0,8,4,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x32629231482a49cc4482906962882),(1,p 0x32629229482649cc3462905922082)] ?_
  decide +kernel

theorem step35191 : Forces 13 101 9 [1,0,0,3,0,6,0,0,4,8,5,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15721 : Forces 13 101 8 [1,0,0,3,0,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step35185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35186⟩, step35187⟩, True.intro⟩, step35188⟩, True.intro⟩, step35189⟩, step35190⟩, True.intro⟩, step35191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7243 : Forces 13 101 7 [1,0,0,3,0,6,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15721
  decide +kernel

theorem step35192 : Forces 13 101 9 [1,0,0,3,0,0,6,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step134827 : Forces 13 101 11 [1,8,0,3,0,0,6,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134828 : Forces 13 101 11 [1,8,10,3,0,0,6,0,4,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1931492a4a0e4cf1ca40a51852882942),(1,p 0x64c524a9283933c62902946),(1,p 0x64c52499283913462902946)] ?_
  decide +kernel

theorem step211200 : Forces 13 101 12 [1,8,0,3,10,0,6,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211201 : Forces 13 101 12 [1,8,11,3,10,0,6,0,4,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step211202 : Forces 13 101 12 [1,8,0,3,10,11,6,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step211203 : Forces 13 101 12 [1,8,0,3,10,0,6,11,4,0,5,2] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520528e4c9314418834518828c2),(4,p 0xc98a48c520528e4c731439882c518828c2),(2,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step211204 : Forces 13 101 12 [1,8,0,3,10,0,6,0,4,11,5,2] [] Required := by
  refine priced 9997 [(185,p 0x32620e4c8314418834518828c2),(185,p 0x32520e4c731439882c518828c2),(926,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step134829 : Forces 13 101 11 [1,8,0,3,10,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step211200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211201⟩, True.intro⟩, True.intro⟩, step211202⟩, True.intro⟩, step211203⟩, True.intro⟩, step211204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134830 : Forces 13 101 11 [1,8,0,3,0,10,6,0,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step211205 : Forces 13 101 12 [1,8,0,3,0,0,6,10,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211206 : Forces 13 101 12 [1,8,11,3,0,0,6,10,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211207 : Forces 13 101 12 [1,8,0,3,11,0,6,10,4,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step211208 : Forces 13 101 12 [1,8,0,3,0,11,6,10,4,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step211209 : Forces 13 101 12 [1,8,0,3,0,0,6,10,4,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step134831 : Forces 13 101 11 [1,8,0,3,0,0,6,10,4,0,5,2] [] Required := by
  refine splitGap ?_ step211205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211206⟩, True.intro⟩, step211207⟩, step211208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134832 : Forces 13 101 11 [1,8,0,3,0,0,6,0,4,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x64a41c99e39482c518828c2),(1,p 0x54941c89e39482c418820c2)] ?_
  decide +kernel

theorem step74977 : Forces 13 101 10 [1,8,0,3,0,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step134827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134828⟩, True.intro⟩, step134829⟩, step134830⟩, True.intro⟩, step134831⟩, True.intro⟩, step134832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35193 : Forces 13 101 9 [1,8,0,3,0,0,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step74977
  decide +kernel

theorem step35194 : Forces 13 101 9 [1,0,8,3,0,0,6,0,4,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x32629254941c99e394814a3162882),(384,p 0x32629254941c99e394814a3122082),(769,p 0x3262924c941c89a314814a3122082)] ?_
  decide +kernel

theorem step35195 : Forces 13 101 9 [1,0,0,3,8,0,6,0,4,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x32629264c41c99062883107962882),(285,p 0x32629264b41c99062883106962882),(572,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step35196 : Forces 13 101 9 [1,0,0,3,0,8,6,0,4,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step35197 : Forces 13 101 9 [1,0,0,3,0,0,6,8,4,0,5,2] [] Required := by
  refine priced 5002 [(249,p 0x326292314818a3934c82907962882),(149,p 0x326292314818a3933c72905962882),(25,p 0x3262922d4814a3933c72905922082),(373,p 0x631848a1082)] ?_
  decide +kernel

theorem step35198 : Forces 13 101 9 [1,0,0,3,0,0,6,0,4,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step15722 : Forces 13 101 8 [1,0,0,3,0,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step35192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35193⟩, step35194⟩, True.intro⟩, step35195⟩, step35196⟩, True.intro⟩, step35197⟩, True.intro⟩, step35198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7244 : Forces 13 101 7 [1,0,0,3,0,0,6,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15722
  decide +kernel

theorem step7245 : Forces 13 101 7 [1,0,0,3,0,0,0,6,4,0,5,2] [] Required := by
  refine priced 9997 [(816,p 0x64c52462905534472906962882),(204,p 0x64c52462904d33462905922082),(102,p 0x44631838a1082),(307,p 0x3c631838a1082),(102,p 0xf18c60a1082),(102,p 0x18c60a1082),(408,p 0xa1082)] ?_
  decide +kernel

theorem step7246 : Forces 13 101 7 [1,0,0,3,0,0,0,0,4,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x195513c72906922082),(1,p 0x134d13c62904922082),(2,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step2896 : Forces 13 101 6 [1,0,0,3,0,0,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step7239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7240⟩, step7241⟩, True.intro⟩, step7242⟩, step7243⟩, step7244⟩, step7245⟩, True.intro⟩, step7246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2897 : Forces 13 101 6 [1,0,0,3,0,0,0,0,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d34472905962882),(1,p 0x3262d46534d13c62904922082),(1,p 0x3262d44d344f34529038e1882)] ?_
  decide +kernel

theorem step15723 : Forces 13 101 8 [1,5,0,3,0,0,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step15724 : Forces 13 101 8 [1,5,7,3,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0xc98b51965755320a41051862883142),(104,p 0xc98b5196575531ca40e51862883142),(48,p 0xc98b5196575511ca40e51862883142),(19,p 0xc98b5196574511ca40e51852882942),(200,p 0xc98b51965745118a40c51852882942),(200,p 0xc98b51965545118a40c51852882942),(19,p 0xc98b5195d545118a40c51852882942),(19,p 0xc98b5195d144f18a40a51852882942),(57,p 0x3262d46574513c52902946),(38,p 0x3262d46554513c52902946),(19,p 0x3262d45554513452902946),(915,p 0x64c5a8aa289e314a)] ?_
  decide +kernel

theorem step15725 : Forces 13 101 8 [1,5,0,3,7,0,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(556,p 0xc98b519655448314418834518828c2),(277,p 0xc98b51955344731439882c518828c2),(278,p 0xc98b51955344731439882c418820c2),(556,p 0x19316a2689e318c)] ?_
  decide +kernel

theorem step35199 : Forces 13 101 9 [1,5,0,3,0,7,0,0,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step35200 : Forces 13 101 9 [1,5,8,3,0,7,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(588,p 0x3262d465954839888e520528c2944),(588,p 0xc98b51755120e61e3148),(589,p 0xc98b5154511ce61a2948)] ?_
  decide +kernel

theorem step35201 : Forces 13 101 9 [1,5,0,3,8,7,0,0,0,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step74978 : Forces 13 101 10 [1,5,0,3,0,7,8,0,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74979 : Forces 13 101 10 [1,5,9,3,0,7,8,0,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74980 : Forces 13 101 10 [1,5,0,3,9,7,8,0,0,4,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659290712830841442083c618830c2),(2,p 0xc98b51954841c420c2c418820c2),(3,p 0x64c5a8aa2420e)] ?_
  decide +kernel

theorem step134833 : Forces 13 101 11 [1,5,0,3,0,7,8,9,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134834 : Forces 13 101 11 [1,5,10,3,0,7,8,9,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step134835 : Forces 13 101 11 [1,5,0,3,10,7,8,9,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134836 : Forces 13 101 11 [1,5,0,3,0,7,8,9,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step211210 : Forces 13 101 12 [1,5,0,3,0,7,8,9,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step211211 : Forces 13 101 12 [1,5,11,3,0,7,8,9,0,4,10,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step211212 : Forces 13 101 12 [1,5,0,3,11,7,8,9,0,4,10,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211213 : Forces 13 101 12 [1,5,0,3,0,7,8,9,11,4,10,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step134837 : Forces 13 101 11 [1,5,0,3,0,7,8,9,0,4,10,2] [] Required := by
  refine splitGap ?_ step211210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211211⟩, True.intro⟩, step211212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74981 : Forces 13 101 10 [1,5,0,3,0,7,8,9,0,4,0,2] [] Required := by
  refine splitGap ?_ step134833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134834⟩, True.intro⟩, step134835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134836⟩, True.intro⟩, step134837⟩, True.intro⟩
  decide +kernel

theorem step74982 : Forces 13 101 10 [1,5,0,3,0,7,8,0,9,4,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74983 : Forces 13 101 10 [1,5,0,3,0,7,8,0,0,4,9,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step35202 : Forces 13 101 9 [1,5,0,3,0,7,8,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step74978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74979⟩, True.intro⟩, step74980⟩, True.intro⟩, True.intro⟩, step74981⟩, step74982⟩, True.intro⟩, step74983⟩, True.intro⟩
  decide +kernel

theorem step74984 : Forces 13 101 10 [1,5,0,3,0,7,0,8,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74985 : Forces 13 101 10 [1,5,9,3,0,7,0,8,0,4,0,2] [] Required := by
  refine priced 10002 [(370,p 0x3262d464c4a0b94731120a40c51862883142),(186,p 0x3262d464c4a0890730d18a40c51852882942),(555,p 0x64c5a8a94941120e61a2948),(185,p 0x64c5a899294111ce61a2948),(556,p 0x64c5a899294111ce6162948)] ?_
  decide +kernel

theorem step74986 : Forces 13 101 10 [1,5,0,3,9,7,0,8,0,4,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134838 : Forces 13 101 11 [1,5,0,3,0,7,9,8,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134839 : Forces 13 101 11 [1,5,10,3,0,7,9,8,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step134840 : Forces 13 101 11 [1,5,0,3,10,7,9,8,0,4,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134841 : Forces 13 101 11 [1,5,0,3,0,7,9,8,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134842 : Forces 13 101 11 [1,5,0,3,0,7,9,8,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step74987 : Forces 13 101 10 [1,5,0,3,0,7,9,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step134838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134839⟩, True.intro⟩, step134840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134841⟩, True.intro⟩, step134842⟩, True.intro⟩
  decide +kernel

theorem step74988 : Forces 13 101 10 [1,5,0,3,0,7,0,8,9,4,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134843 : Forces 13 101 11 [1,5,0,3,0,7,0,8,0,4,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134844 : Forces 13 101 11 [1,5,10,3,0,7,0,8,0,4,9,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step134845 : Forces 13 101 11 [1,5,0,3,10,7,0,8,0,4,9,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step303748 : Forces 13 101 13 [1,5,0,3,0,7,10,8,0,4,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303749 : Forces 13 101 13 [1,5,12,3,0,7,10,8,0,4,9,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step303750 : Forces 13 101 13 [1,5,0,3,12,7,10,8,0,4,9,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step303751 : Forces 13 101 13 [1,5,0,3,0,7,10,8,12,4,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step211214 : Forces 13 101 12 [1,5,0,3,0,7,10,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step303748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303749⟩, True.intro⟩, step303750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134846 : Forces 13 101 11 [1,5,0,3,0,7,10,8,0,4,9,2] [] Required := by
  refine advance 10 12 ?_ step211214
  decide +kernel

theorem step134847 : Forces 13 101 11 [1,5,0,3,0,7,0,8,10,4,9,2] [] Required := by
  refine priced 9999 [(508,p 0x1320e61e39482c418820c2),(678,p 0x1320e61e394824418820c2),(339,p 0x111ce61e314824418820c2),(170,p 0x1e39cc34629020c6)] ?_
  decide +kernel

theorem step74989 : Forces 13 101 10 [1,5,0,3,0,7,0,8,0,4,9,2] [] Required := by
  refine splitGap ?_ step134843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134844⟩, True.intro⟩, step134845⟩, True.intro⟩, step134846⟩, True.intro⟩, step134847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35203 : Forces 13 101 9 [1,5,0,3,0,7,0,8,0,4,0,2] [] Required := by
  refine splitGap ?_ step74984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74985⟩, True.intro⟩, step74986⟩, True.intro⟩, step74987⟩, True.intro⟩, step74988⟩, True.intro⟩, step74989⟩, True.intro⟩
  decide +kernel

theorem step35204 : Forces 13 101 9 [1,5,0,3,0,7,0,0,8,4,0,2] [] Required := by
  refine priced 10003 [(714,p 0x64c5a862d265520e61e39482c418820c2),(238,p 0x64c5a862d255520e61e39482c418820c2),(477,p 0x64c5a862d25511ce61e39482c418820c2)] ?_
  decide +kernel

theorem step74990 : Forces 13 101 10 [1,5,0,3,0,7,0,0,0,4,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74991 : Forces 13 101 10 [1,5,9,3,0,7,0,0,0,4,8,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step74992 : Forces 13 101 10 [1,5,0,3,9,7,0,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step211215 : Forces 13 101 12 [1,5,0,3,0,7,9,0,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step211216 : Forces 13 101 12 [1,5,11,3,0,7,9,0,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211217 : Forces 13 101 12 [1,5,0,3,11,7,9,0,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377224 : Forces 13 101 14 [1,5,0,3,0,7,9,11,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377225 : Forces 13 101 14 [1,5,13,3,0,7,9,11,0,4,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step377226 : Forces 13 101 14 [1,5,0,3,13,7,9,11,0,4,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step377227 : Forces 13 101 14 [1,5,0,3,0,7,9,11,13,4,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step303752 : Forces 13 101 13 [1,5,0,3,0,7,9,11,0,4,8,2] [] Required := by
  refine splitGap ?_ step377224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377225⟩, True.intro⟩, step377226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211218 : Forces 13 101 12 [1,5,0,3,0,7,9,11,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303752
  decide +kernel

theorem step211219 : Forces 13 101 12 [1,5,0,3,0,7,9,0,11,4,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134848 : Forces 13 101 11 [1,5,0,3,0,7,9,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step211215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211216⟩, True.intro⟩, step211217⟩, True.intro⟩, True.intro⟩, step211218⟩, step211219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74993 : Forces 13 101 10 [1,5,0,3,0,7,9,0,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134848
  decide +kernel

theorem step211220 : Forces 13 101 12 [1,5,0,3,0,7,0,9,0,4,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211221 : Forces 13 101 12 [1,5,11,3,0,7,0,9,0,4,8,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211222 : Forces 13 101 12 [1,5,0,3,11,7,0,9,0,4,8,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377228 : Forces 13 101 14 [1,5,0,3,0,7,11,9,0,4,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377229 : Forces 13 101 14 [1,5,13,3,0,7,11,9,0,4,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step377230 : Forces 13 101 14 [1,5,0,3,13,7,11,9,0,4,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step377231 : Forces 13 101 14 [1,5,0,3,0,7,11,9,13,4,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step303753 : Forces 13 101 13 [1,5,0,3,0,7,11,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step377228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377229⟩, True.intro⟩, step377230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211223 : Forces 13 101 12 [1,5,0,3,0,7,11,9,0,4,8,2] [] Required := by
  refine advance 9 11 ?_ step303753
  decide +kernel

theorem step211224 : Forces 13 101 12 [1,5,0,3,0,7,0,9,11,4,8,2] [] Required := by
  refine priced 10002 [(1333,p 0x1320e61e314824418820c2),(334,p 0x111ce61a314824418820c2),(1000,p 0x1ce7162948)] ?_
  decide +kernel

theorem step134849 : Forces 13 101 11 [1,5,0,3,0,7,0,9,0,4,8,2] [] Required := by
  refine splitGap ?_ step211220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211221⟩, True.intro⟩, step211222⟩, True.intro⟩, step211223⟩, True.intro⟩, step211224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74994 : Forces 13 101 10 [1,5,0,3,0,7,0,9,0,4,8,2] [] Required := by
  refine advance 10 12 ?_ step134849
  decide +kernel

theorem step74995 : Forces 13 101 10 [1,5,0,3,0,7,0,0,9,4,8,2] [] Required := by
  refine priced 10002 [(556,p 0x5d320e61e394824418820c2),(370,p 0x5d120e61e314824418820c2),(555,p 0x55120e61e314824418820c2),(186,p 0x5511ce61e314824418820c2),(370,p 0x44f1ce61a2948)] ?_
  decide +kernel

theorem step35205 : Forces 13 101 9 [1,5,0,3,0,7,0,0,0,4,8,2] [] Required := by
  refine splitGap ?_ step74990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74991⟩, True.intro⟩, step74992⟩, True.intro⟩, step74993⟩, step74994⟩, step74995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15726 : Forces 13 101 8 [1,5,0,3,0,7,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step35199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35200⟩, True.intro⟩, step35201⟩, True.intro⟩, step35202⟩, step35203⟩, step35204⟩, True.intro⟩, step35205⟩, True.intro⟩
  decide +kernel

end Pure13L101
