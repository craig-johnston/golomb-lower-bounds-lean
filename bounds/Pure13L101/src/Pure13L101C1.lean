import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1 : Forces 13 101 2 [0,0,0,0,0,0,0,0,0,0,0,0] [1] Required := by
  refine priced 18 [(1,p 0x6596596534d13cb2cb),(1,p 0x6596594d344f349249),(1,p 0x6596534d13cd2c71c7),(6,p 0x18c603)] ?_
  decide +kernel

theorem step8 : Forces 13 101 3 [1,0,0,0,0,0,0,0,0,0,0,0] [2] Required := by
  refine priced 18 [(1,p 0x32cb2cb29a689e5962882),(1,p 0x32cb2ca69a279a4922082),(1,p 0x32cb29a689e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step379 : Forces 13 101 5 [1,2,0,0,0,0,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0x196596594d344f2c518828c2),(1,p 0x196596534d13cd24418820c2),(1,p 0x196594d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step380 : Forces 13 101 5 [1,2,4,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0xcb2cb2baa9a278c41862083102),(385,p 0xcb2cb2aa689e68a41852082902),(384,p 0xcb2cae9a689e58841842082102),(289,p 0xcb2caa9a289e58841842082102),(384,p 0xcb2caa9a279a58841842082102),(1026,p 0x32caa9a679a294a),(353,p 0x32baa9a279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step1422 : Forces 13 101 6 [1,2,0,4,0,0,0,0,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca69a239482c518828c2),(1,p 0xcb2cb29a689e314824418820c2),(1,p 0xcb2ca69a279a29481c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1423 : Forces 13 101 6 [1,2,5,4,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 18 [(1,p 0x6596596534d11ca40a51852882942),(1,p 0xcb2cb29a689e3148),(1,p 0xcb2ca69a279a2948),(6,p 0x6318)] ?_
  decide +kernel

theorem step1424 : Forces 13 101 6 [1,2,0,4,5,0,0,0,0,0,0,0] [] Required := by
  refine priced 10000 [(270,p 0x6596596574c831441883c618830c2),(361,p 0x6596596534c831439882c518828c2),(270,p 0x65965965344831439882c518828c2),(90,p 0x6596594d344731439882c518828c2),(180,p 0x1965925291e318c),(30,p 0x1964c52839ce),(180,p 0x1964a52839ce)] ?_
  decide +kernel

theorem step1425 : Forces 13 101 6 [1,2,0,4,0,5,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414834618830c2),(52,p 0x65965965524e622414834518820c2),(769,p 0x65965955320e61e394824418820c2),(154,p 0x65965955120e61a314824418820c2),(154,p 0x6596534d120e61a314824418820c2),(307,p 0x64c5ac4210),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step1426 : Forces 13 101 6 [1,2,0,4,0,0,5,0,0,0,0,0] [] Required := by
  refine priced 10004 [(455,p 0x65965964a41c9a241482c518828c2),(227,p 0x65965954941c89e39482c518820c2),(227,p 0x65965954941c89e394824418820c2),(455,p 0x6596574c841c89a314824418820c2),(1363,p 0x325ad6),(1364,p 0x6318)] ?_
  decide +kernel

theorem step1427 : Forces 13 101 6 [1,2,0,4,0,0,0,5,0,0,0,0] [] Required := by
  refine priced 10000 [(615,p 0x65965931282e9a2414834518828c2),(154,p 0x6596592d282689a31482c418820c2),(462,p 0x65965525282289a314824418820c2),(154,p 0x1964a528318c),(153,p 0x3262d6),(924,p 0x325ad6)] ?_
  decide +kernel

theorem step1428 : Forces 13 101 6 [1,2,0,4,0,0,0,0,5,0,0,0] [] Required := by
  refine priced 10003 [(233,p 0x65964c524cae99e394834518828c2),(232,p 0x65964c524ba699e394834518828c2),(233,p 0x65964c524ba699e39482c518828c2),(465,p 0x65964c524ba699e39482c418820c2),(232,p 0x19316b1e318c)] ?_
  decide +kernel

theorem step1429 : Forces 13 101 6 [1,2,0,4,0,0,0,0,0,5,0,0] [] Required := by
  refine priced 10004 [(455,p 0x659316a32caa9a241482c518828c2),(227,p 0x659316a32aa689e39482c518820c2),(227,p 0x659316a32aa689e394824418820c2),(455,p 0x659316a2e9a289a314824418820c2),(1363,p 0x325ad6),(1364,p 0x6318)] ?_
  decide +kernel

theorem step4050 : Forces 13 101 7 [1,2,0,4,0,0,0,0,0,0,5,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca69a239482c518828c2),(1,p 0x64c62ccb29a689e314824418820c2),(1,p 0x64c62cca69a279a29481c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4051 : Forces 13 101 7 [1,2,6,4,0,0,0,0,0,0,5,0] [] Required := by
  refine priced 18 [(1,p 0x3263166596534d11ca40a51852882942),(1,p 0x64c62ccb29a689e3148),(1,p 0x64c62cca69a279a2948),(6,p 0x6318)] ?_
  decide +kernel

theorem step4052 : Forces 13 101 7 [1,2,0,4,6,0,0,0,0,0,5,0] [] Required := by
  refine priced 100 [(1,p 0x3263166596534c831441883c718828c2),(8,p 0x3263166596534c831439882c518828c2),(1,p 0x3263166594d344831439882c518828c2),(1,p 0x326316659451447314318824418820c2),(46,p 0x6318)] ?_
  decide +kernel

theorem step4053 : Forces 13 101 7 [1,2,0,4,0,6,0,0,0,0,5,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665965524e62241482c518828c2),(227,p 0x32631665955320e61e39482c518820c2),(227,p 0x32631665955320e61e394824418820c2),(455,p 0x3263166574d120e61a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step4054 : Forces 13 101 7 [1,2,0,4,0,0,6,0,0,0,5,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665964a41c9a241482c518828c2),(227,p 0x32631665954941c89e39482c518820c2),(227,p 0x32631665954941c89e394824418820c2),(455,p 0x3263166574c841c89a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step4055 : Forces 13 101 7 [1,2,0,4,0,0,0,6,0,0,5,0] [] Required := by
  refine priced 10000 [(268,p 0x326316659312832aa2414834518828c2),(17,p 0x3263166593128269a2394834518828c2),(453,p 0x3263166593128269a239482c518828c2),(17,p 0x32631665931282289e31482c518828c2),(470,p 0x32631665525282289a314824418820c2),(25,p 0x19318b18a51134b14a41220c4),(59,p 0xc98c58c528318c),(4178,p 0x6318)] ?_
  decide +kernel

theorem step4056 : Forces 13 101 7 [1,2,0,4,0,0,0,0,6,0,5,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524ca69a239482c518828c2),(666,p 0x32631664c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step4057 : Forces 13 101 7 [1,2,0,4,0,0,0,0,0,6,5,0] [] Required := by
  refine priced 10004 [(455,p 0x326316318a32caa9a241482c518828c2),(227,p 0x326316318a32aa689e39482c518820c2),(227,p 0x326316318a32aa689e394824418820c2),(455,p 0x326316318a2e9a289a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step10117 : Forces 13 101 8 [1,2,0,4,0,0,0,0,0,0,5,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step10118 : Forces 13 101 8 [1,2,7,4,0,0,0,0,0,0,5,6] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step10119 : Forces 13 101 8 [1,2,0,4,7,0,0,0,0,0,5,6] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step21507 : Forces 13 101 9 [1,2,0,4,0,7,0,0,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step21508 : Forces 13 101 9 [1,2,8,4,0,7,0,0,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21509 : Forces 13 101 9 [1,2,0,4,8,7,0,0,0,0,5,6] [] Required := by
  refine priced 10004 [(233,p 0x32cb2992730839441c83c618830c2),(542,p 0x32cb2992730839439c82c518828c2),(233,p 0x32caa992730839439c82c518828c2),(155,p 0x194d13c739839ca)] ?_
  decide +kernel

theorem step21510 : Forces 13 101 9 [1,2,0,4,0,7,8,0,0,0,5,6] [] Required := by
  refine priced 10002 [(303,p 0x32cb25a0e290622414834618830c2),(455,p 0x32caa4a0e21061e394824418820c2),(454,p 0x32ba64a0e21061e314824418820c2),(152,p 0x32ba6420e21061e314824418820c2),(151,p 0xa5284210)] ?_
  decide +kernel

theorem step21511 : Forces 13 101 9 [1,2,0,4,0,7,0,8,0,0,5,6] [] Required := by
  refine priced 10002 [(513,p 0x32c98941728e622414834618830c2),(256,p 0x32c94941320e61e314824418820c2),(385,p 0x32b92941120e61a314824418820c2),(128,p 0xa52839ce)] ?_
  decide +kernel

theorem step21512 : Forces 13 101 9 [1,2,0,4,0,7,0,0,8,0,5,6] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step21513 : Forces 13 101 9 [1,2,0,4,0,7,0,0,0,8,5,6] [] Required := by
  refine priced 9997 [(333,p 0x1965728e622414834618830c2),(334,p 0x1955320e61e394824418820c2),(666,p 0x1755120e61e314824418820c2)] ?_
  decide +kernel

theorem step10120 : Forces 13 101 8 [1,2,0,4,0,7,0,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step21507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21508⟩, True.intro⟩, step21509⟩, True.intro⟩, step21510⟩, step21511⟩, step21512⟩, step21513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21514 : Forces 13 101 9 [1,2,0,4,0,0,7,0,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21515 : Forces 13 101 9 [1,2,8,4,0,0,7,0,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21516 : Forces 13 101 9 [1,2,0,4,8,0,7,0,0,0,5,6] [] Required := by
  refine priced 9998 [(89,p 0x32cb24a0e4c8314418834618830c2),(90,p 0x32cb24a0e4c8314398834518828c2),(714,p 0x32cb24a0e4c831439882c518828c2),(89,p 0x32caa4a0e44831439882c518828c2),(89,p 0x32ca6420e44731439882c518828c2),(179,p 0xa528318c)] ?_
  decide +kernel

theorem step21517 : Forces 13 101 9 [1,2,0,4,0,8,7,0,0,0,5,6] [] Required := by
  refine priced 10002 [(303,p 0x32cb25a0e290622414834618830c2),(455,p 0x32caa4a0e21061e394824418820c2),(454,p 0x32ba64a0e21061e314824418820c2),(152,p 0x32ba6420e21061e314824418820c2),(151,p 0xa5284210)] ?_
  decide +kernel

theorem step48923 : Forces 13 101 10 [1,2,0,4,0,0,7,8,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step48924 : Forces 13 101 10 [1,2,9,4,0,0,7,8,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48925 : Forces 13 101 10 [1,2,0,4,9,0,7,8,0,0,5,6] [] Required := by
  refine priced 10002 [(175,p 0x1964c4a04a4e4c831441883c618828c2),(702,p 0x1964c4a04a4e4c831439882c518828c2),(176,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step48926 : Forces 13 101 10 [1,2,0,4,0,9,7,8,0,0,5,6] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a05a4e252622414834518828c2),(909,p 0xcae4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step48927 : Forces 13 101 10 [1,2,0,4,0,0,7,8,9,0,5,6] [] Required := by
  refine priced 10001 [(471,p 0x19314918a40b51c9a2414834518828c2),(117,p 0xc98a48b52089e39482c518820c2),(118,p 0x64c52489e39482c418820c2),(235,p 0x64c52489e314824418820c2),(353,p 0x64b52489a314824418820c2)] ?_
  decide +kernel

theorem step99612 : Forces 13 101 11 [1,2,0,4,0,0,7,8,0,9,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99613 : Forces 13 101 11 [1,2,10,4,0,0,7,8,0,9,5,6] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99614 : Forces 13 101 11 [1,2,0,4,10,0,7,8,0,9,5,6] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step253058 : Forces 13 101 13 [1,2,0,4,0,10,7,8,0,9,5,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253059 : Forces 13 101 13 [1,2,12,4,0,10,7,8,0,9,5,6] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253060 : Forces 13 101 13 [1,2,0,4,12,10,7,8,0,9,5,6] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step253061 : Forces 13 101 13 [1,2,0,4,0,10,7,8,12,9,5,6] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step165669 : Forces 13 101 12 [1,2,0,4,0,10,7,8,0,9,5,6] [] Required := by
  refine splitGap ?_ step253058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253059⟩, True.intro⟩, step253060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99615 : Forces 13 101 11 [1,2,0,4,0,10,7,8,0,9,5,6] [] Required := by
  refine advance 10 12 ?_ step165669
  decide +kernel

theorem step99616 : Forces 13 101 11 [1,2,0,4,0,0,7,8,10,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step48928 : Forces 13 101 10 [1,2,0,4,0,0,7,8,0,9,5,6] [] Required := by
  refine splitGap ?_ step99612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99613⟩, True.intro⟩, step99614⟩, step99615⟩, True.intro⟩, True.intro⟩, step99616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21518 : Forces 13 101 9 [1,2,0,4,0,0,7,8,0,0,5,6] [] Required := by
  refine splitGap ?_ step48923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48924⟩, True.intro⟩, step48925⟩, step48926⟩, True.intro⟩, True.intro⟩, step48927⟩, step48928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21519 : Forces 13 101 9 [1,2,0,4,0,0,7,0,8,0,5,6] [] Required := by
  refine priced 8 [(1,p 0x3262925c941c99e39482c518820c2)] ?_
  decide +kernel

theorem step48929 : Forces 13 101 10 [1,2,0,4,0,0,7,0,0,8,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48930 : Forces 13 101 10 [1,2,9,4,0,0,7,0,0,8,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48931 : Forces 13 101 10 [1,2,0,4,9,0,7,0,0,8,5,6] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step48932 : Forces 13 101 10 [1,2,0,4,0,9,7,0,0,8,5,6] [] Required := by
  refine priced 4999 [(128,p 0xcae520e25062241482c518828c2),(385,p 0xcaa4a0e21061e394824418820c2),(256,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step99617 : Forces 13 101 11 [1,2,0,4,0,0,7,9,0,8,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99618 : Forces 13 101 11 [1,2,10,4,0,0,7,9,0,8,5,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99619 : Forces 13 101 11 [1,2,0,4,10,0,7,9,0,8,5,6] [] Required := by
  refine priced 28 [(1,p 0x64c4a04a4e4c8314418834518828c2),(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x64b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step253062 : Forces 13 101 13 [1,2,0,4,0,10,7,9,0,8,5,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253063 : Forces 13 101 13 [1,2,12,4,0,10,7,9,0,8,5,6] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step253064 : Forces 13 101 13 [1,2,0,4,12,10,7,9,0,8,5,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step253065 : Forces 13 101 13 [1,2,0,4,0,10,7,9,12,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step165670 : Forces 13 101 12 [1,2,0,4,0,10,7,9,0,8,5,6] [] Required := by
  refine splitGap ?_ step253062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253063⟩, True.intro⟩, step253064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99620 : Forces 13 101 11 [1,2,0,4,0,10,7,9,0,8,5,6] [] Required := by
  refine advance 10 12 ?_ step165670
  decide +kernel

theorem step99621 : Forces 13 101 11 [1,2,0,4,0,0,7,9,10,8,5,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step48933 : Forces 13 101 10 [1,2,0,4,0,0,7,9,0,8,5,6] [] Required := by
  refine splitGap ?_ step99617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99618⟩, True.intro⟩, step99619⟩, step99620⟩, True.intro⟩, True.intro⟩, step99621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48934 : Forces 13 101 10 [1,2,0,4,0,0,7,0,9,8,5,6] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21520 : Forces 13 101 9 [1,2,0,4,0,0,7,0,0,8,5,6] [] Required := by
  refine splitGap ?_ step48929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48930⟩, True.intro⟩, step48931⟩, step48932⟩, True.intro⟩, step48933⟩, step48934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10121 : Forces 13 101 8 [1,2,0,4,0,0,7,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step21514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21515⟩, True.intro⟩, step21516⟩, step21517⟩, True.intro⟩, step21518⟩, step21519⟩, step21520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21521 : Forces 13 101 9 [1,2,0,4,0,0,0,7,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step21522 : Forces 13 101 9 [1,2,8,4,0,0,0,7,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21523 : Forces 13 101 9 [1,2,0,4,8,0,0,7,0,0,5,6] [] Required := by
  refine priced 10000 [(270,p 0x32c9894134c8314418834518828c2),(541,p 0x32c9894134c831439882c518828c2),(270,p 0x32c94941344831439882c518828c2)] ?_
  decide +kernel

theorem step21524 : Forces 13 101 9 [1,2,0,4,0,8,0,7,0,0,5,6] [] Required := by
  refine priced 10003 [(417,p 0x32c98941724e622414834618830c2),(833,p 0x32b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step48935 : Forces 13 101 10 [1,2,0,4,0,0,8,7,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step48936 : Forces 13 101 10 [1,2,9,4,0,0,8,7,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48937 : Forces 13 101 10 [1,2,0,4,9,0,8,7,0,0,5,6] [] Required := by
  refine priced 10002 [(175,p 0x1964c4a04a4e4c831441883c618828c2),(702,p 0x1964c4a04a4e4c831439882c518828c2),(176,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step48938 : Forces 13 101 10 [1,2,0,4,0,9,8,7,0,0,5,6] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a05a4e252622414834518828c2),(909,p 0xcae4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step48939 : Forces 13 101 10 [1,2,0,4,0,0,8,7,9,0,5,6] [] Required := by
  refine priced 10001 [(471,p 0x19314918a40b51c9a2414834518828c2),(117,p 0xc98a48b52089e39482c518820c2),(118,p 0x64c52489e39482c418820c2),(235,p 0x64c52489e314824418820c2),(353,p 0x64b52489a314824418820c2)] ?_
  decide +kernel

theorem step99622 : Forces 13 101 11 [1,2,0,4,0,0,8,7,0,9,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99623 : Forces 13 101 11 [1,2,10,4,0,0,8,7,0,9,5,6] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step99624 : Forces 13 101 11 [1,2,0,4,10,0,8,7,0,9,5,6] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99625 : Forces 13 101 11 [1,2,0,4,0,10,8,7,0,9,5,6] [] Required := by
  refine priced 10002 [(588,p 0x64c4a0524e25262241482c518828c2),(392,p 0x2e525025271e314824418820c2),(393,p 0x1525281a314824418820c2)] ?_
  decide +kernel

theorem step99626 : Forces 13 101 11 [1,2,0,4,0,0,8,7,10,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step48940 : Forces 13 101 10 [1,2,0,4,0,0,8,7,0,9,5,6] [] Required := by
  refine splitGap ?_ step99622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99623⟩, True.intro⟩, step99624⟩, step99625⟩, True.intro⟩, True.intro⟩, step99626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21525 : Forces 13 101 9 [1,2,0,4,0,0,8,7,0,0,5,6] [] Required := by
  refine splitGap ?_ step48935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48936⟩, True.intro⟩, step48937⟩, step48938⟩, True.intro⟩, True.intro⟩, step48939⟩, step48940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21526 : Forces 13 101 9 [1,2,0,4,0,0,0,7,8,0,5,6] [] Required := by
  refine priced 8 [(1,p 0x3262922d482699e39482c518820c2)] ?_
  decide +kernel

theorem step48941 : Forces 13 101 10 [1,2,0,4,0,0,0,7,0,8,5,6] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step48942 : Forces 13 101 10 [1,2,9,4,0,0,0,7,0,8,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48943 : Forces 13 101 10 [1,2,0,4,9,0,0,7,0,8,5,6] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step99627 : Forces 13 101 11 [1,2,0,4,0,9,0,7,0,8,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99628 : Forces 13 101 11 [1,2,10,4,0,9,0,7,0,8,5,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99629 : Forces 13 101 11 [1,2,0,4,10,9,0,7,0,8,5,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step99630 : Forces 13 101 11 [1,2,0,4,0,9,10,7,0,8,5,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step99631 : Forces 13 101 11 [1,2,0,4,0,9,0,7,10,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48944 : Forces 13 101 10 [1,2,0,4,0,9,0,7,0,8,5,6] [] Required := by
  refine splitGap ?_ step99627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99628⟩, True.intro⟩, step99629⟩, True.intro⟩, step99630⟩, True.intro⟩, step99631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99632 : Forces 13 101 11 [1,2,0,4,0,0,9,7,0,8,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99633 : Forces 13 101 11 [1,2,10,4,0,0,9,7,0,8,5,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99634 : Forces 13 101 11 [1,2,0,4,10,0,9,7,0,8,5,6] [] Required := by
  refine priced 28 [(1,p 0x64c4a04a4e4c8314418834518828c2),(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x64b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step99635 : Forces 13 101 11 [1,2,0,4,0,10,9,7,0,8,5,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step99636 : Forces 13 101 11 [1,2,0,4,0,0,9,7,10,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step48945 : Forces 13 101 10 [1,2,0,4,0,0,9,7,0,8,5,6] [] Required := by
  refine splitGap ?_ step99632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99633⟩, True.intro⟩, step99634⟩, step99635⟩, True.intro⟩, True.intro⟩, step99636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48946 : Forces 13 101 10 [1,2,0,4,0,0,0,7,9,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step21527 : Forces 13 101 9 [1,2,0,4,0,0,0,7,0,8,5,6] [] Required := by
  refine splitGap ?_ step48941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48942⟩, True.intro⟩, step48943⟩, step48944⟩, step48945⟩, True.intro⟩, step48946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10122 : Forces 13 101 8 [1,2,0,4,0,0,0,7,0,0,5,6] [] Required := by
  refine splitGap ?_ step21521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21522⟩, True.intro⟩, step21523⟩, step21524⟩, step21525⟩, True.intro⟩, step21526⟩, step21527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10123 : Forces 13 101 8 [1,2,0,4,0,0,0,0,7,0,5,6] [] Required := by
  refine priced 10000 [(667,p 0x64c524ca69a239482c518828c2),(666,p 0x64c5249a689e314824418820c2)] ?_
  decide +kernel

theorem step21528 : Forces 13 101 9 [1,2,0,4,0,0,0,0,0,7,5,6] [8] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step21529 : Forces 13 101 9 [1,2,8,4,0,0,0,0,0,7,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21530 : Forces 13 101 9 [1,2,0,4,8,0,0,0,0,7,5,6] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step48947 : Forces 13 101 10 [1,2,0,4,0,8,0,0,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48948 : Forces 13 101 10 [1,2,9,4,0,8,0,0,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48949 : Forces 13 101 10 [1,2,0,4,9,8,0,0,0,7,5,6] [] Required := by
  refine priced 9 [(1,p 0xcae990730739439c82c518828c2),(1,p 0x9a239ce),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step48950 : Forces 13 101 10 [1,2,0,4,0,8,9,0,0,7,5,6] [] Required := by
  refine priced 10002 [(1111,p 0xcaa4a0e21061e394824418820c2),(556,p 0xba6420e21061e314824418820c2),(555,p 0x8420294a)] ?_
  decide +kernel

theorem step99637 : Forces 13 101 11 [1,2,0,4,0,8,0,9,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99638 : Forces 13 101 11 [1,2,10,4,0,8,0,9,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step99639 : Forces 13 101 11 [1,2,0,4,10,8,0,9,0,7,5,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step99640 : Forces 13 101 11 [1,2,0,4,0,8,10,9,0,7,5,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99641 : Forces 13 101 11 [1,2,0,4,0,8,0,9,10,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48951 : Forces 13 101 10 [1,2,0,4,0,8,0,9,0,7,5,6] [] Required := by
  refine splitGap ?_ step99637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99638⟩, True.intro⟩, step99639⟩, True.intro⟩, step99640⟩, True.intro⟩, step99641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48952 : Forces 13 101 10 [1,2,0,4,0,8,0,0,9,7,5,6] [] Required := by
  refine priced 10002 [(278,p 0x65524e622414834618830c2),(833,p 0x55320e61e394824418820c2),(278,p 0x4d120e61a314824418820c2),(555,p 0x4210)] ?_
  decide +kernel

theorem step21531 : Forces 13 101 9 [1,2,0,4,0,8,0,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step48947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48948⟩, True.intro⟩, step48949⟩, True.intro⟩, step48950⟩, step48951⟩, step48952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48953 : Forces 13 101 10 [1,2,0,4,0,0,8,0,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48954 : Forces 13 101 10 [1,2,9,4,0,0,8,0,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48955 : Forces 13 101 10 [1,2,0,4,9,0,8,0,0,7,5,6] [] Required := by
  refine priced 9 [(1,p 0xcaa4a0e44731439882c518828c2),(2,p 0x4c8420318c)] ?_
  decide +kernel

theorem step48956 : Forces 13 101 10 [1,2,0,4,0,9,8,0,0,7,5,6] [] Required := by
  refine priced 10002 [(1111,p 0xcaa4a0e21061e394824418820c2),(556,p 0xba6420e21061e314824418820c2),(555,p 0x8420294a)] ?_
  decide +kernel

theorem step99642 : Forces 13 101 11 [1,2,0,4,0,0,8,9,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99643 : Forces 13 101 11 [1,2,10,4,0,0,8,9,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step99644 : Forces 13 101 11 [1,2,0,4,10,0,8,9,0,7,5,6] [] Required := by
  refine priced 9997 [(357,p 0x64c4a0524e4c8314418834518828c2),(714,p 0x64a4a04a4e44731439882c518828c2),(1072,p 0x94a4318c)] ?_
  decide +kernel

theorem step99645 : Forces 13 101 11 [1,2,0,4,0,10,8,9,0,7,5,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step99646 : Forces 13 101 11 [1,2,0,4,0,0,8,9,10,7,5,6] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step48957 : Forces 13 101 10 [1,2,0,4,0,0,8,9,0,7,5,6] [] Required := by
  refine splitGap ?_ step99642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99643⟩, True.intro⟩, step99644⟩, step99645⟩, True.intro⟩, True.intro⟩, step99646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48958 : Forces 13 101 10 [1,2,0,4,0,0,8,0,9,7,5,6] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21532 : Forces 13 101 9 [1,2,0,4,0,0,8,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step48953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48954⟩, True.intro⟩, step48955⟩, step48956⟩, True.intro⟩, step48957⟩, step48958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48959 : Forces 13 101 10 [1,2,0,4,0,0,0,8,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step48960 : Forces 13 101 10 [1,2,9,4,0,0,0,8,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48961 : Forces 13 101 10 [1,2,0,4,9,0,0,8,0,7,5,6] [] Required := by
  refine priced 10000 [(741,p 0xc9894134c831439882c518828c2),(370,p 0xc94941344831439882c518828c2),(370,p 0x1e318c)] ?_
  decide +kernel

theorem step99647 : Forces 13 101 11 [1,2,0,4,0,9,0,8,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99648 : Forces 13 101 11 [1,2,10,4,0,9,0,8,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step99649 : Forces 13 101 11 [1,2,0,4,10,9,0,8,0,7,5,6] [] Required := by
  refine priced 28 [(1,p 0x64c4a0992730839441c834518828c2),(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x64b4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step99650 : Forces 13 101 11 [1,2,0,4,0,9,10,8,0,7,5,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step99651 : Forces 13 101 11 [1,2,0,4,0,9,0,8,10,7,5,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step48962 : Forces 13 101 10 [1,2,0,4,0,9,0,8,0,7,5,6] [] Required := by
  refine splitGap ?_ step99647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99648⟩, True.intro⟩, step99649⟩, True.intro⟩, step99650⟩, True.intro⟩, step99651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99652 : Forces 13 101 11 [1,2,0,4,0,0,9,8,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step99653 : Forces 13 101 11 [1,2,10,4,0,0,9,8,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step99654 : Forces 13 101 11 [1,2,0,4,10,0,9,8,0,7,5,6] [] Required := by
  refine priced 28 [(1,p 0x64c4a04a4e4c8314418834518828c2),(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x64b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step349034 : Forces 13 101 14 [1,2,0,4,0,10,9,8,0,7,5,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349035 : Forces 13 101 14 [1,2,13,4,0,10,9,8,0,7,5,6] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step349036 : Forces 13 101 14 [1,2,0,4,13,10,9,8,0,7,5,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step349037 : Forces 13 101 14 [1,2,0,4,0,10,9,8,13,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step253066 : Forces 13 101 13 [1,2,0,4,0,10,9,8,0,7,5,6] [] Required := by
  refine splitGap ?_ step349034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349035⟩, True.intro⟩, step349036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165671 : Forces 13 101 12 [1,2,0,4,0,10,9,8,0,7,5,6] [] Required := by
  refine advance 9 11 ?_ step253066
  decide +kernel

theorem step99655 : Forces 13 101 11 [1,2,0,4,0,10,9,8,0,7,5,6] [] Required := by
  refine advance 10 12 ?_ step165671
  decide +kernel

theorem step99656 : Forces 13 101 11 [1,2,0,4,0,0,9,8,10,7,5,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step48963 : Forces 13 101 10 [1,2,0,4,0,0,9,8,0,7,5,6] [] Required := by
  refine splitGap ?_ step99652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99653⟩, True.intro⟩, step99654⟩, step99655⟩, True.intro⟩, True.intro⟩, step99656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48964 : Forces 13 101 10 [1,2,0,4,0,0,0,8,9,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step21533 : Forces 13 101 9 [1,2,0,4,0,0,0,8,0,7,5,6] [] Required := by
  refine splitGap ?_ step48959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48960⟩, True.intro⟩, step48961⟩, step48962⟩, step48963⟩, True.intro⟩, step48964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21534 : Forces 13 101 9 [1,2,0,4,0,0,0,0,8,7,5,6] [] Required := by
  refine priced 8 [(1,p 0xba699e39482c518820c2)] ?_
  decide +kernel

theorem step10124 : Forces 13 101 8 [1,2,0,4,0,0,0,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step21528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21529⟩, True.intro⟩, step21530⟩, step21531⟩, step21532⟩, step21533⟩, step21534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4058 : Forces 13 101 7 [1,2,0,4,0,0,0,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step10117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10118⟩, True.intro⟩, step10119⟩, step10120⟩, step10121⟩, step10122⟩, step10123⟩, step10124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1430 : Forces 13 101 6 [1,2,0,4,0,0,0,0,0,0,5,0] [] Required := by
  refine splitGap ?_ step4050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4051⟩, True.intro⟩, step4052⟩, step4053⟩, step4054⟩, step4055⟩, step4056⟩, step4057⟩, True.intro⟩, step4058⟩
  decide +kernel

theorem step4059 : Forces 13 101 7 [1,2,0,4,0,0,0,0,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step4060 : Forces 13 101 7 [1,2,6,4,0,0,0,0,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step4061 : Forces 13 101 7 [1,2,0,4,6,0,0,0,0,0,0,5] [] Required := by
  refine priced 9999 [(297,p 0x196596534c8314418834518828c2),(446,p 0x196596534c831439882c518828c2),(298,p 0x1965955344831439882c518828c2),(37,p 0x196595533c731439882c518828c2),(112,p 0x65929291e318c)] ?_
  decide +kernel

end Pure13L101
