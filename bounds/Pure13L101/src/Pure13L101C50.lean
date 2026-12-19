import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10589 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,6,4,0] [7] Required := by
  refine priced 18 [(1,p 0x326316318a3262504d344f2c518828c2),(1,p 0x326316318a324a504d13cd24418820c2),(1,p 0x326316318a264a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step10590 : Forces 13 101 8 [1,2,7,0,0,0,0,5,0,6,4,0] [] Required := by
  refine collision 0 3 9 11 10 ?_
  decide +kernel

theorem step10591 : Forces 13 101 8 [1,2,0,7,0,0,0,5,0,6,4,0] [] Required := by
  refine priced 10000 [(268,p 0x19318b18c519312832aa2414834518828c2),(17,p 0x19318b18c5193128269a2394834518828c2),(453,p 0x19318b18c5193128269a239482c518828c2),(17,p 0x19318b18c51931282289e31482c518828c2),(470,p 0x19318b18c51525282289a314824418820c2),(25,p 0x19318b18c51134b14a41220c4),(59,p 0xc98c58c628318c),(4178,p 0x6318)] ?_
  decide +kernel

theorem step10592 : Forces 13 101 8 [1,2,0,0,7,0,0,5,0,6,4,0] [] Required := by
  refine priced 10000 [(833,p 0x19318b18c519312826990628f2c518828c2),(834,p 0x19318b18c51325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step10593 : Forces 13 101 8 [1,2,0,0,0,7,0,5,0,6,4,0] [] Required := by
  refine priced 9999 [(476,p 0x19318b18c51931282e51cc45134618830c2),(357,p 0x19318b18c5172d282241cc34d24418820c2),(238,p 0x19318b18c51525282241cc34b1c318818c2),(239,p 0x19318b18c51325282239cc34b1c318818c2),(238,p 0x19318b18c51325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step10594 : Forces 13 101 8 [1,2,0,0,0,0,7,5,0,6,4,0] [] Required := by
  refine priced 10000 [(588,p 0x19318b18c519312814939144f2c518820c2),(588,p 0xc98c58c628b9494113cd24418820c2),(589,p 0x326316318a14948f34b1c318818c2),(3529,p 0x6318)] ?_
  decide +kernel

theorem step10595 : Forces 13 101 8 [1,2,0,0,0,0,0,5,7,6,4,0] [] Required := by
  refine priced 18 [(1,p 0x19318b18c50c62463104d344f2c518828c2),(1,p 0xc98c58c62863124d13cd24418820c2),(1,p 0x64c62c631444f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step22711 : Forces 13 101 9 [1,2,0,0,0,0,0,5,0,6,4,7] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22712 : Forces 13 101 9 [1,2,8,0,0,0,0,5,0,6,4,7] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step22713 : Forces 13 101 9 [1,2,0,8,0,0,0,5,0,6,4,7] [] Required := by
  refine priced 10002 [(175,p 0x1931282e9a241482c518828c2),(351,p 0x1931282a8a239482c518828c2),(878,p 0x1729282289e314824418820c2),(175,p 0x89a294a)] ?_
  decide +kernel

theorem step22714 : Forces 13 101 9 [1,2,0,0,8,0,0,5,0,6,4,7] [] Required := by
  refine priced 9999 [(833,p 0x1931282a890628d2c518828c2),(834,p 0x1325282278c628b1c318818c2),(833,p 0x3c63182108)] ?_
  decide +kernel

theorem step51095 : Forces 13 101 10 [1,2,0,0,0,8,0,5,0,6,4,7] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step51096 : Forces 13 101 10 [1,2,9,0,0,8,0,5,0,6,4,7] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51097 : Forces 13 101 10 [1,2,0,9,0,8,0,5,0,6,4,7] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step51098 : Forces 13 101 10 [1,2,0,0,9,8,0,5,0,6,4,7] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step51099 : Forces 13 101 10 [1,2,0,0,0,8,9,5,0,6,4,7] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step51100 : Forces 13 101 10 [1,2,0,0,0,8,0,5,9,6,4,7] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22715 : Forces 13 101 9 [1,2,0,0,0,8,0,5,0,6,4,7] [] Required := by
  refine splitGap ?_ step51095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51096⟩, step51097⟩, step51098⟩, True.intro⟩, step51099⟩, True.intro⟩, step51100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22716 : Forces 13 101 9 [1,2,0,0,0,0,8,5,0,6,4,7] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(370,p 0x12948f2cb1c318818c2),(741,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step22717 : Forces 13 101 9 [1,2,0,0,0,0,0,5,8,6,4,7] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10596 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,6,4,7] [] Required := by
  refine splitGap ?_ step22711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22712⟩, step22713⟩, step22714⟩, step22715⟩, step22716⟩, True.intro⟩, step22717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4264 : Forces 13 101 7 [1,2,0,0,0,0,0,5,0,6,4,0] [] Required := by
  refine splitGap ?_ step10589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10590⟩, step10591⟩, step10592⟩, step10593⟩, step10594⟩, True.intro⟩, step10595⟩, True.intro⟩, True.intro⟩, step10596⟩
  decide +kernel

theorem step10597 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step10598 : Forces 13 101 8 [1,2,7,0,0,0,0,5,0,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step22718 : Forces 13 101 9 [1,2,0,7,0,0,0,5,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step22719 : Forces 13 101 9 [1,2,8,7,0,0,0,5,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22720 : Forces 13 101 9 [1,2,0,7,8,0,0,5,0,0,4,6] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step51101 : Forces 13 101 10 [1,2,0,7,0,8,0,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51102 : Forces 13 101 10 [1,2,9,7,0,8,0,5,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step51103 : Forces 13 101 10 [1,2,0,7,9,8,0,5,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step166390 : Forces 13 101 12 [1,2,0,7,0,8,9,5,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166391 : Forces 13 101 12 [1,2,11,7,0,8,9,5,0,0,4,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step166392 : Forces 13 101 12 [1,2,0,7,11,8,9,5,0,0,4,6] [] Required := by
  refine priced 10000 [(455,p 0x32c98940b49c4a4c34618828c2),(454,p 0x32c98940949c4a4c34618828c2)] ?_
  decide +kernel

theorem step166393 : Forces 13 101 12 [1,2,0,7,0,8,9,5,11,0,4,6] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step253504 : Forces 13 101 13 [1,2,0,7,0,8,9,5,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253505 : Forces 13 101 13 [1,2,12,7,0,8,9,5,0,11,4,6] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step349398 : Forces 13 101 14 [1,2,0,7,12,8,9,5,0,11,4,6] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349399 : Forces 13 101 14 [1,2,13,7,12,8,9,5,0,11,4,6] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349400 : Forces 13 101 14 [1,2,0,7,12,8,9,5,13,11,4,6] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step253506 : Forces 13 101 13 [1,2,0,7,12,8,9,5,0,11,4,6] [] Required := by
  refine splitGap ?_ step349398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253507 : Forces 13 101 13 [1,2,0,7,0,8,9,5,12,11,4,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step166394 : Forces 13 101 12 [1,2,0,7,0,8,9,5,0,11,4,6] [] Required := by
  refine splitGap ?_ step253504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253505⟩, True.intro⟩, step253506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101380 : Forces 13 101 11 [1,2,0,7,0,8,9,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step166390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166391⟩, True.intro⟩, step166392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166393⟩, step166394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51104 : Forces 13 101 10 [1,2,0,7,0,8,9,5,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101380
  decide +kernel

theorem step51105 : Forces 13 101 10 [1,2,0,7,0,8,0,5,9,0,4,6] [] Required := by
  refine priced 10000 [(769,p 0x19314918a41524e622394834518828c2),(385,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step166395 : Forces 13 101 12 [1,2,0,7,0,8,0,5,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166396 : Forces 13 101 12 [1,2,11,7,0,8,0,5,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166397 : Forces 13 101 12 [1,2,0,7,11,8,0,5,0,9,4,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step166398 : Forces 13 101 12 [1,2,0,7,0,8,11,5,0,9,4,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166399 : Forces 13 101 12 [1,2,0,7,0,8,0,5,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101381 : Forces 13 101 11 [1,2,0,7,0,8,0,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step166395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166396⟩, True.intro⟩, step166397⟩, True.intro⟩, step166398⟩, True.intro⟩, step166399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51106 : Forces 13 101 10 [1,2,0,7,0,8,0,5,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101381
  decide +kernel

theorem step22721 : Forces 13 101 9 [1,2,0,7,0,8,0,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51102⟩, True.intro⟩, step51103⟩, True.intro⟩, step51104⟩, True.intro⟩, step51105⟩, step51106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51107 : Forces 13 101 10 [1,2,0,7,0,0,8,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51108 : Forces 13 101 10 [1,2,9,7,0,0,8,5,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step51109 : Forces 13 101 10 [1,2,0,7,9,0,8,5,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step166400 : Forces 13 101 12 [1,2,0,7,0,9,8,5,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166401 : Forces 13 101 12 [1,2,11,7,0,9,8,5,0,0,4,6] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step166402 : Forces 13 101 12 [1,2,0,7,11,9,8,5,0,0,4,6] [] Required := by
  refine priced 12 [(1,p 0x32c98940b49c4a4c34618830c2)] ?_
  decide +kernel

theorem step166403 : Forces 13 101 12 [1,2,0,7,0,9,8,5,11,0,4,6] [] Required := by
  refine priced 10002 [(476,p 0x64c52462902d472241482c518828c2),(953,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step253508 : Forces 13 101 13 [1,2,0,7,0,9,8,5,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253509 : Forces 13 101 13 [1,2,12,7,0,9,8,5,0,11,4,6] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step253510 : Forces 13 101 13 [1,2,0,7,12,9,8,5,0,11,4,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step253511 : Forces 13 101 13 [1,2,0,7,0,9,8,5,12,11,4,6] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step166404 : Forces 13 101 12 [1,2,0,7,0,9,8,5,0,11,4,6] [] Required := by
  refine splitGap ?_ step253508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253509⟩, True.intro⟩, step253510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101382 : Forces 13 101 11 [1,2,0,7,0,9,8,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step166400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166401⟩, True.intro⟩, step166402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166403⟩, step166404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51110 : Forces 13 101 10 [1,2,0,7,0,9,8,5,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101382
  decide +kernel

theorem step51111 : Forces 13 101 10 [1,2,0,7,0,0,8,5,9,0,4,6] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step51112 : Forces 13 101 10 [1,2,0,7,0,0,8,5,0,9,4,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22722 : Forces 13 101 9 [1,2,0,7,0,0,8,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51108⟩, True.intro⟩, step51109⟩, step51110⟩, True.intro⟩, True.intro⟩, step51111⟩, step51112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22723 : Forces 13 101 9 [1,2,0,7,0,0,0,5,8,0,4,6] [] Required := by
  refine priced 10000 [(256,p 0x32629231482a9a2394834618830c2),(513,p 0x32629231482a9a239482c518828c2),(385,p 0x325a9229482689a314824418820c2),(384,p 0x1e318c)] ?_
  decide +kernel

theorem step51113 : Forces 13 101 10 [1,2,0,7,0,0,0,5,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51114 : Forces 13 101 10 [1,2,9,7,0,0,0,5,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step51115 : Forces 13 101 10 [1,2,0,7,9,0,0,5,0,8,4,6] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step166405 : Forces 13 101 12 [1,2,0,7,0,9,0,5,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166406 : Forces 13 101 12 [1,2,11,7,0,9,0,5,0,8,4,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step166407 : Forces 13 101 12 [1,2,0,7,11,9,0,5,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step349401 : Forces 13 101 14 [1,2,0,7,0,9,11,5,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349402 : Forces 13 101 14 [1,2,13,7,0,9,11,5,0,8,4,6] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step349403 : Forces 13 101 14 [1,2,0,7,13,9,11,5,0,8,4,6] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step349404 : Forces 13 101 14 [1,2,0,7,0,9,11,5,13,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step253512 : Forces 13 101 13 [1,2,0,7,0,9,11,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step349401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349402⟩, True.intro⟩, step349403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166408 : Forces 13 101 12 [1,2,0,7,0,9,11,5,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253512
  decide +kernel

theorem step166409 : Forces 13 101 12 [1,2,0,7,0,9,0,5,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101383 : Forces 13 101 11 [1,2,0,7,0,9,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step166405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166406⟩, True.intro⟩, step166407⟩, True.intro⟩, step166408⟩, True.intro⟩, step166409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51116 : Forces 13 101 10 [1,2,0,7,0,9,0,5,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101383
  decide +kernel

theorem step166410 : Forces 13 101 12 [1,2,0,7,0,0,9,5,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step166411 : Forces 13 101 12 [1,2,11,7,0,0,9,5,0,8,4,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step166412 : Forces 13 101 12 [1,2,0,7,11,0,9,5,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step349405 : Forces 13 101 14 [1,2,0,7,0,11,9,5,0,8,4,6] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349406 : Forces 13 101 14 [1,2,13,7,0,11,9,5,0,8,4,6] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step349407 : Forces 13 101 14 [1,2,0,7,13,11,9,5,0,8,4,6] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step349408 : Forces 13 101 14 [1,2,0,7,0,11,9,5,13,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step253513 : Forces 13 101 13 [1,2,0,7,0,11,9,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step349405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349406⟩, True.intro⟩, step349407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166413 : Forces 13 101 12 [1,2,0,7,0,11,9,5,0,8,4,6] [] Required := by
  refine advance 9 11 ?_ step253513
  decide +kernel

theorem step166414 : Forces 13 101 12 [1,2,0,7,0,0,9,5,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step101384 : Forces 13 101 11 [1,2,0,7,0,0,9,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step166410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166411⟩, True.intro⟩, step166412⟩, step166413⟩, True.intro⟩, True.intro⟩, step166414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51117 : Forces 13 101 10 [1,2,0,7,0,0,9,5,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101384
  decide +kernel

theorem step51118 : Forces 13 101 10 [1,2,0,7,0,0,0,5,9,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22724 : Forces 13 101 9 [1,2,0,7,0,0,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step51113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51114⟩, True.intro⟩, step51115⟩, step51116⟩, step51117⟩, True.intro⟩, step51118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10599 : Forces 13 101 8 [1,2,0,7,0,0,0,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step22718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22719⟩, True.intro⟩, step22720⟩, step22721⟩, step22722⟩, True.intro⟩, step22723⟩, step22724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22725 : Forces 13 101 9 [1,2,0,0,7,0,0,5,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22726 : Forces 13 101 9 [1,2,8,0,7,0,0,5,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22727 : Forces 13 101 9 [1,2,0,8,7,0,0,5,0,0,4,6] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step51119 : Forces 13 101 10 [1,2,0,0,7,8,0,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step51120 : Forces 13 101 10 [1,2,9,0,7,8,0,5,0,0,4,6] [] Required := by
  refine priced 10002 [(488,p 0x1964b4a0992730939478c41862083102),(1219,p 0xca64a504473982908),(1220,p 0x2e992940739c2108),(244,p 0x94a439ce)] ?_
  decide +kernel

theorem step51121 : Forces 13 101 10 [1,2,0,9,7,8,0,5,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step51122 : Forces 13 101 10 [1,2,0,0,7,8,9,5,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51123 : Forces 13 101 10 [1,2,0,0,7,8,0,5,9,0,4,6] [] Required := by
  refine priced 9997 [(317,p 0x19314918a41724e612728f34618830c2),(477,p 0x19314918a41524e612728d2c518828c2),(158,p 0x19314918a41324e610728d2c518828c2),(159,p 0x2d4a0e73891c318818c2)] ?_
  decide +kernel

theorem step166415 : Forces 13 101 12 [1,2,0,0,7,8,0,5,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166416 : Forces 13 101 12 [1,2,11,0,7,8,0,5,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step253514 : Forces 13 101 13 [1,2,0,11,7,8,0,5,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253515 : Forces 13 101 13 [1,2,12,11,7,8,0,5,0,9,4,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step404138 : Forces 13 101 15 [1,2,0,11,7,8,12,5,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404139 : Forces 13 101 15 [1,2,14,11,7,8,12,5,0,9,4,6] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step404140 : Forces 13 101 15 [1,2,0,11,7,8,12,5,14,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step349409 : Forces 13 101 14 [1,2,0,11,7,8,12,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step404138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253516 : Forces 13 101 13 [1,2,0,11,7,8,12,5,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349409
  decide +kernel

theorem step253517 : Forces 13 101 13 [1,2,0,11,7,8,0,5,12,9,4,6] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step166417 : Forces 13 101 12 [1,2,0,11,7,8,0,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step253514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253516⟩, True.intro⟩, step253517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166418 : Forces 13 101 12 [1,2,0,0,7,8,11,5,0,9,4,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166419 : Forces 13 101 12 [1,2,0,0,7,8,0,5,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step101385 : Forces 13 101 11 [1,2,0,0,7,8,0,5,0,9,4,6] [] Required := by
  refine splitGap ?_ step166415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166416⟩, step166417⟩, True.intro⟩, True.intro⟩, step166418⟩, True.intro⟩, step166419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51124 : Forces 13 101 10 [1,2,0,0,7,8,0,5,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101385
  decide +kernel

theorem step22728 : Forces 13 101 9 [1,2,0,0,7,8,0,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51120⟩, step51121⟩, True.intro⟩, True.intro⟩, step51122⟩, True.intro⟩, step51123⟩, step51124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51125 : Forces 13 101 10 [1,2,0,0,7,0,8,5,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51126 : Forces 13 101 10 [1,2,9,0,7,0,8,5,0,0,4,6] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step51127 : Forces 13 101 10 [1,2,0,9,7,0,8,5,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step51128 : Forces 13 101 10 [1,2,0,0,7,9,8,5,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step51129 : Forces 13 101 10 [1,2,0,0,7,0,8,5,9,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step51130 : Forces 13 101 10 [1,2,0,0,7,0,8,5,0,9,4,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step22729 : Forces 13 101 9 [1,2,0,0,7,0,8,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step51125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51126⟩, step51127⟩, True.intro⟩, step51128⟩, True.intro⟩, True.intro⟩, step51129⟩, step51130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22730 : Forces 13 101 9 [1,2,0,0,7,0,0,5,8,0,4,6] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step51131 : Forces 13 101 10 [1,2,0,0,7,0,0,5,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step51132 : Forces 13 101 10 [1,2,9,0,7,0,0,5,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step51133 : Forces 13 101 10 [1,2,0,9,7,0,0,5,0,8,4,6] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step166420 : Forces 13 101 12 [1,2,0,0,7,9,0,5,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166421 : Forces 13 101 12 [1,2,11,0,7,9,0,5,0,8,4,6] [] Required := by
  refine priced 10000 [(769,p 0x64c4a0990730839468a41852082902),(1539,p 0x264a504473982908)] ?_
  decide +kernel

theorem step166422 : Forces 13 101 12 [1,2,0,11,7,9,0,5,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step166423 : Forces 13 101 12 [1,2,0,0,7,9,11,5,0,8,4,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step166424 : Forces 13 101 12 [1,2,0,0,7,9,0,5,11,8,4,6] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step101386 : Forces 13 101 11 [1,2,0,0,7,9,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step166420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166421⟩, step166422⟩, True.intro⟩, True.intro⟩, step166423⟩, True.intro⟩, step166424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51134 : Forces 13 101 10 [1,2,0,0,7,9,0,5,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101386
  decide +kernel

theorem step166425 : Forces 13 101 12 [1,2,0,0,7,0,9,5,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166426 : Forces 13 101 12 [1,2,11,0,7,0,9,5,0,8,4,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step166427 : Forces 13 101 12 [1,2,0,11,7,0,9,5,0,8,4,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step166428 : Forces 13 101 12 [1,2,0,0,7,11,9,5,0,8,4,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step166429 : Forces 13 101 12 [1,2,0,0,7,0,9,5,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101387 : Forces 13 101 11 [1,2,0,0,7,0,9,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step166425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166426⟩, step166427⟩, True.intro⟩, step166428⟩, True.intro⟩, True.intro⟩, step166429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51135 : Forces 13 101 10 [1,2,0,0,7,0,9,5,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101387
  decide +kernel

theorem step51136 : Forces 13 101 10 [1,2,0,0,7,0,0,5,9,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22731 : Forces 13 101 9 [1,2,0,0,7,0,0,5,0,8,4,6] [] Required := by
  refine splitGap ?_ step51131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51132⟩, step51133⟩, True.intro⟩, step51134⟩, step51135⟩, True.intro⟩, step51136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10600 : Forces 13 101 8 [1,2,0,0,7,0,0,5,0,0,4,6] [] Required := by
  refine splitGap ?_ step22725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22726⟩, step22727⟩, True.intro⟩, step22728⟩, step22729⟩, True.intro⟩, step22730⟩, step22731⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
