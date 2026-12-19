import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4275 : Forces 13 101 7 [1,2,0,0,0,0,0,0,0,5,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62c63146594d344f2c518828c2),(1,p 0x64c62c63146534d13cd24418820c2),(1,p 0x64c62c63144d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4276 : Forces 13 101 7 [1,2,6,0,0,0,0,0,0,5,4,0] [] Required := by
  refine collision 0 3 9 11 9 ?_
  decide +kernel

theorem step4277 : Forces 13 101 7 [1,2,0,6,0,0,0,0,0,5,4,0] [] Required := by
  refine priced 10002 [(175,p 0x326316318a32cae9a239482c518828c2),(351,p 0x326316318a32ba689e31482c518828c2),(351,p 0x326316318a32aa689e314824418820c2),(176,p 0x326316318a329a689e314824418820c2),(351,p 0x326316318a2e9a289e314824418820c2),(175,p 0x64c62c9a279a294a),(877,p 0x19318b2279a294a)] ?_
  decide +kernel

theorem step4278 : Forces 13 101 7 [1,2,0,0,6,0,0,0,0,5,4,0] [] Required := by
  refine priced 10000 [(833,p 0x326316318a32ba6890628f2c518828c2),(834,p 0x326316318a2e9a278c628b1c318818c2),(833,p 0x64c62c89e318c)] ?_
  decide +kernel

theorem step4279 : Forces 13 101 7 [1,2,0,0,0,6,0,0,0,5,4,0] [] Required := by
  refine priced 10001 [(185,p 0x326316318a32ba641cc44d24418820c2),(371,p 0x326316318a32aa241cc44d24418820c2),(555,p 0x326316318a32aa241cc3cd24418820c2),(370,p 0x326316318a2eaa241cc3cd24418820c2),(371,p 0x326316318a2a9a241cc3cd1c318818c2),(185,p 0x18c608420294a)] ?_
  decide +kernel

theorem step4280 : Forces 13 101 7 [1,2,0,0,0,0,6,0,0,5,4,0] [] Required := by
  refine priced 10000 [(370,p 0x326316318a32b96839344f2c518828c2),(124,p 0x326316318a32b94839144f2c518828c2),(370,p 0x326316318a32a9283913cd24418820c2),(247,p 0x326316318a2e99083913cb24418820c2),(617,p 0x326316318a2a890838f34b1c318818c2),(371,p 0xc98c5884206962108)] ?_
  decide +kernel

theorem step4281 : Forces 13 101 7 [1,2,0,0,0,0,0,6,0,5,4,0] [] Required := by
  refine priced 10003 [(244,p 0x326316318a32625055144d2c518828c2),(488,p 0x326316318a325a504d144d2c418820c2),(244,p 0x326316318a325a504d13cd24418820c2),(244,p 0x326316318a2e52504513cd24418820c2),(487,p 0xc98c58c6284a5244f34b1c318818c2),(488,p 0x19318b1e6962108)] ?_
  decide +kernel

theorem step4282 : Forces 13 101 7 [1,2,0,0,0,0,0,0,6,5,4,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994d344f2c518828c2),(1,p 0x326316318a18c4934d13cd24418820c2),(1,p 0x19318b18c51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step10613 : Forces 13 101 8 [1,2,0,0,0,0,0,0,0,5,4,6] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step10614 : Forces 13 101 8 [1,2,7,0,0,0,0,0,0,5,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step10615 : Forces 13 101 8 [1,2,0,7,0,0,0,0,0,5,4,6] [] Required := by
  refine priced 10001 [(417,p 0x32caa8a239482c518828c2),(833,p 0x32aa289e314824418820c2),(208,p 0x2e9a279a294824418820c2),(1042,p 0x2279a294a)] ?_
  decide +kernel

theorem step10616 : Forces 13 101 8 [1,2,0,0,7,0,0,0,0,5,4,6] [] Required := by
  refine priced 10003 [(556,p 0x32caa890628f2c518828c2),(1111,p 0x2e8a278c628b1c318818c2),(555,p 0x2a8a268c628b1c318818c2),(556,p 0x113c63182108),(555,p 0x1084063182108)] ?_
  decide +kernel

theorem step10617 : Forces 13 101 8 [1,2,0,0,0,7,0,0,0,5,4,6] [] Required := by
  refine priced 9 [(1,p 0x32ba241cc3cd24418820c2),(1,p 0x2a89e39cc3491c318818c2),(2,p 0x111ce7162108)] ?_
  decide +kernel

theorem step10618 : Forces 13 101 8 [1,2,0,0,0,0,7,0,0,5,4,6] [] Required := by
  refine priced 9999 [(175,p 0x32c96839144f2c518828c2),(88,p 0x32b9483913cf2c518828c2),(526,p 0x32a9283913cd24418820c2),(615,p 0x2e890838f34b1c318818c2),(877,p 0x2a890838f2cb1c318818c2),(1228,p 0x84206962108)] ?_
  decide +kernel

theorem step10619 : Forces 13 101 8 [1,2,0,0,0,0,0,7,0,5,4,6] [] Required := by
  refine priced 9998 [(317,p 0x32625055144d2c518828c2),(635,p 0x325a504513cd24418820c2),(635,p 0x2a4a5044f34b1c318818c2),(318,p 0x4a5244d2c91c318818c2),(158,p 0x4a523cd2c91c318818c2),(1588,p 0x1e6962108)] ?_
  decide +kernel

theorem step10620 : Forces 13 101 8 [1,2,0,0,0,0,0,0,7,5,4,6] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step4283 : Forces 13 101 7 [1,2,0,0,0,0,0,0,0,5,4,6] [] Required := by
  refine splitGap ?_ step10613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10614⟩, step10615⟩, step10616⟩, step10617⟩, step10618⟩, step10619⟩, step10620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1500 : Forces 13 101 6 [1,2,0,0,0,0,0,0,0,5,4,0] [] Required := by
  refine splitGap ?_ step4275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4276⟩, step4277⟩, step4278⟩, step4279⟩, step4280⟩, step4281⟩, step4282⟩, True.intro⟩, True.intro⟩, step4283⟩
  decide +kernel

theorem step4284 : Forces 13 101 7 [1,2,0,0,0,0,0,0,0,0,4,5] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f2c518828c2),(1,p 0x196534d13cd24418820c2),(1,p 0x194d344f34b1c318818c2)] ?_
  decide +kernel

theorem step4285 : Forces 13 101 7 [1,2,6,0,0,0,0,0,0,0,4,5] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step10621 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step10622 : Forces 13 101 8 [1,2,7,6,0,0,0,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step10623 : Forces 13 101 8 [1,2,0,6,7,0,0,0,0,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x6595d344831439882c518828c2),(1,p 0xaa689e318c)] ?_
  decide +kernel

theorem step22774 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step22775 : Forces 13 101 9 [1,2,8,6,0,7,0,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step101408 : Forces 13 101 11 [1,2,0,6,8,7,0,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step101409 : Forces 13 101 11 [1,2,10,6,8,7,0,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step166518 : Forces 13 101 12 [1,2,0,6,8,7,10,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step166519 : Forces 13 101 12 [1,2,11,6,8,7,10,0,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step166520 : Forces 13 101 12 [1,2,0,6,8,7,10,11,0,0,4,5] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step253595 : Forces 13 101 13 [1,2,0,6,8,7,10,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253596 : Forces 13 101 13 [1,2,12,6,8,7,10,0,11,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step253597 : Forces 13 101 13 [1,2,0,6,8,7,10,12,11,0,4,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step253598 : Forces 13 101 13 [1,2,0,6,8,7,10,0,11,12,4,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step166521 : Forces 13 101 12 [1,2,0,6,8,7,10,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step253595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253597⟩, True.intro⟩, step253598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166522 : Forces 13 101 12 [1,2,0,6,8,7,10,0,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101410 : Forces 13 101 11 [1,2,0,6,8,7,10,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step166518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166520⟩, step166521⟩, step166522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101411 : Forces 13 101 11 [1,2,0,6,8,7,0,10,0,0,4,5] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step166523 : Forces 13 101 12 [1,2,0,6,8,7,0,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step166524 : Forces 13 101 12 [1,2,11,6,8,7,0,0,10,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step253599 : Forces 13 101 13 [1,2,0,6,8,7,11,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253600 : Forces 13 101 13 [1,2,12,6,8,7,11,0,10,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step253601 : Forces 13 101 13 [1,2,0,6,8,7,11,12,10,0,4,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step253602 : Forces 13 101 13 [1,2,0,6,8,7,11,0,10,12,4,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step166525 : Forces 13 101 12 [1,2,0,6,8,7,11,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step253599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253601⟩, True.intro⟩, step253602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166526 : Forces 13 101 12 [1,2,0,6,8,7,0,11,10,0,4,5] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step166527 : Forces 13 101 12 [1,2,0,6,8,7,0,0,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101412 : Forces 13 101 11 [1,2,0,6,8,7,0,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step166523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166525⟩, step166526⟩, True.intro⟩, step166527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101413 : Forces 13 101 11 [1,2,0,6,8,7,0,0,0,10,4,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step51233 : Forces 13 101 10 [1,2,0,6,8,7,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101410⟩, step101411⟩, step101412⟩, step101413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22776 : Forces 13 101 9 [1,2,0,6,8,7,0,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51233
  decide +kernel

theorem step101414 : Forces 13 101 11 [1,2,0,6,0,7,8,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step101415 : Forces 13 101 11 [1,2,10,6,0,7,8,0,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x174c8420314a),(1,p 0x264210)] ?_
  decide +kernel

theorem step166528 : Forces 13 101 12 [1,2,0,6,10,7,8,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step166529 : Forces 13 101 12 [1,2,11,6,10,7,8,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step253603 : Forces 13 101 13 [1,2,0,6,10,7,8,11,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253604 : Forces 13 101 13 [1,2,12,6,10,7,8,11,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253605 : Forces 13 101 13 [1,2,0,6,10,7,8,11,12,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step253606 : Forces 13 101 13 [1,2,0,6,10,7,8,11,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166530 : Forces 13 101 12 [1,2,0,6,10,7,8,11,0,0,4,5] [] Required := by
  refine splitGap ?_ step253603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253605⟩, step253606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253607 : Forces 13 101 13 [1,2,0,6,10,7,8,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253608 : Forces 13 101 13 [1,2,12,6,10,7,8,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step253609 : Forces 13 101 13 [1,2,0,6,10,7,8,12,11,0,4,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step253610 : Forces 13 101 13 [1,2,0,6,10,7,8,0,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166531 : Forces 13 101 12 [1,2,0,6,10,7,8,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step253607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253609⟩, True.intro⟩, step253610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166532 : Forces 13 101 12 [1,2,0,6,10,7,8,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101416 : Forces 13 101 11 [1,2,0,6,10,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step166528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166530⟩, step166531⟩, step166532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166533 : Forces 13 101 12 [1,2,0,6,0,7,8,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166534 : Forces 13 101 12 [1,2,11,6,0,7,8,10,0,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step166535 : Forces 13 101 12 [1,2,0,6,11,7,8,10,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step253611 : Forces 13 101 13 [1,2,0,6,0,7,8,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253612 : Forces 13 101 13 [1,2,12,6,0,7,8,10,11,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step253613 : Forces 13 101 13 [1,2,0,6,12,7,8,10,11,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253614 : Forces 13 101 13 [1,2,0,6,0,7,8,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166536 : Forces 13 101 12 [1,2,0,6,0,7,8,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step253611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253612⟩, True.intro⟩, step253613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166537 : Forces 13 101 12 [1,2,0,6,0,7,8,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101417 : Forces 13 101 11 [1,2,0,6,0,7,8,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step166533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166534⟩, True.intro⟩, step166535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166536⟩, step166537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166538 : Forces 13 101 12 [1,2,0,6,0,7,8,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step166539 : Forces 13 101 12 [1,2,11,6,0,7,8,0,10,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step253615 : Forces 13 101 13 [1,2,0,6,11,7,8,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253616 : Forces 13 101 13 [1,2,12,6,11,7,8,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step349428 : Forces 13 101 14 [1,2,0,6,11,7,8,12,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349429 : Forces 13 101 14 [1,2,13,6,11,7,8,12,10,0,4,5] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step349430 : Forces 13 101 14 [1,2,0,6,11,7,8,12,10,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step253617 : Forces 13 101 13 [1,2,0,6,11,7,8,12,10,0,4,5] [] Required := by
  refine splitGap ?_ step349428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253618 : Forces 13 101 13 [1,2,0,6,11,7,8,0,10,12,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step166540 : Forces 13 101 12 [1,2,0,6,11,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step253615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253617⟩, True.intro⟩, step253618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253619 : Forces 13 101 13 [1,2,0,6,0,7,8,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253620 : Forces 13 101 13 [1,2,12,6,0,7,8,11,10,0,4,5] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step253621 : Forces 13 101 13 [1,2,0,6,12,7,8,11,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step253622 : Forces 13 101 13 [1,2,0,6,0,7,8,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step166541 : Forces 13 101 12 [1,2,0,6,0,7,8,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step253619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253620⟩, True.intro⟩, step253621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166542 : Forces 13 101 12 [1,2,0,6,0,7,8,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101418 : Forces 13 101 11 [1,2,0,6,0,7,8,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step166538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166539⟩, True.intro⟩, step166540⟩, True.intro⟩, True.intro⟩, step166541⟩, True.intro⟩, step166542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166543 : Forces 13 101 12 [1,2,0,6,0,7,8,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step166544 : Forces 13 101 12 [1,2,11,6,0,7,8,0,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step253623 : Forces 13 101 13 [1,2,0,6,11,7,8,0,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step253624 : Forces 13 101 13 [1,2,12,6,11,7,8,0,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step349431 : Forces 13 101 14 [1,2,0,6,11,7,8,12,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349432 : Forces 13 101 14 [1,2,13,6,11,7,8,12,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349433 : Forces 13 101 14 [1,2,0,6,11,7,8,12,13,10,4,5] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step253625 : Forces 13 101 13 [1,2,0,6,11,7,8,12,0,10,4,5] [] Required := by
  refine splitGap ?_ step349431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253626 : Forces 13 101 13 [1,2,0,6,11,7,8,0,12,10,4,5] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step166545 : Forces 13 101 12 [1,2,0,6,11,7,8,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step253623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253625⟩, step253626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166546 : Forces 13 101 12 [1,2,0,6,0,7,8,11,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step253627 : Forces 13 101 13 [1,2,0,6,0,7,8,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step253628 : Forces 13 101 13 [1,2,12,6,0,7,8,0,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253629 : Forces 13 101 13 [1,2,0,6,12,7,8,0,11,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step349434 : Forces 13 101 14 [1,2,0,6,0,7,8,12,11,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349435 : Forces 13 101 14 [1,2,13,6,0,7,8,12,11,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349436 : Forces 13 101 14 [1,2,0,6,13,7,8,12,11,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step253630 : Forces 13 101 13 [1,2,0,6,0,7,8,12,11,10,4,5] [] Required := by
  refine splitGap ?_ step349434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349435⟩, True.intro⟩, step349436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166547 : Forces 13 101 12 [1,2,0,6,0,7,8,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step253627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253628⟩, True.intro⟩, step253629⟩, True.intro⟩, True.intro⟩, step253630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101419 : Forces 13 101 11 [1,2,0,6,0,7,8,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step166543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166544⟩, True.intro⟩, step166545⟩, True.intro⟩, True.intro⟩, step166546⟩, step166547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51234 : Forces 13 101 10 [1,2,0,6,0,7,8,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101415⟩, True.intro⟩, step101416⟩, True.intro⟩, True.intro⟩, step101417⟩, step101418⟩, step101419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22777 : Forces 13 101 9 [1,2,0,6,0,7,8,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51234
  decide +kernel

theorem step101420 : Forces 13 101 11 [1,2,0,6,0,7,0,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101421 : Forces 13 101 11 [1,2,10,6,0,7,0,8,0,0,4,5] [] Required := by
  refine priced 10000 [(256,p 0x1964c4a0992730f1ca40c51862883142),(770,p 0x32c92941320e61e3148),(1025,p 0x3299294111ce61a2948),(770,p 0x4a52)] ?_
  decide +kernel

theorem step166548 : Forces 13 101 12 [1,2,0,6,10,7,0,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166549 : Forces 13 101 12 [1,2,11,6,10,7,0,8,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step253631 : Forces 13 101 13 [1,2,0,6,10,7,11,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step253632 : Forces 13 101 13 [1,2,12,6,10,7,11,8,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step349437 : Forces 13 101 14 [1,2,0,6,10,7,11,8,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349438 : Forces 13 101 14 [1,2,13,6,10,7,11,8,12,0,4,5] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step349439 : Forces 13 101 14 [1,2,0,6,10,7,11,8,12,13,4,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step253633 : Forces 13 101 13 [1,2,0,6,10,7,11,8,12,0,4,5] [] Required := by
  refine splitGap ?_ step349437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253634 : Forces 13 101 13 [1,2,0,6,10,7,11,8,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166550 : Forces 13 101 12 [1,2,0,6,10,7,11,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step253631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253633⟩, step253634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253635 : Forces 13 101 13 [1,2,0,6,10,7,0,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step253636 : Forces 13 101 13 [1,2,12,6,10,7,0,8,11,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step253637 : Forces 13 101 13 [1,2,0,6,10,7,12,8,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253638 : Forces 13 101 13 [1,2,0,6,10,7,0,8,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166551 : Forces 13 101 12 [1,2,0,6,10,7,0,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step253635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253637⟩, True.intro⟩, True.intro⟩, step253638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253639 : Forces 13 101 13 [1,2,0,6,10,7,0,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253640 : Forces 13 101 13 [1,2,12,6,10,7,0,8,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253641 : Forces 13 101 13 [1,2,0,6,10,7,12,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step253642 : Forces 13 101 13 [1,2,0,6,10,7,0,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166552 : Forces 13 101 12 [1,2,0,6,10,7,0,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step253639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253641⟩, True.intro⟩, step253642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101422 : Forces 13 101 11 [1,2,0,6,10,7,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166550⟩, True.intro⟩, step166551⟩, step166552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166553 : Forces 13 101 12 [1,2,0,6,0,7,10,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166554 : Forces 13 101 12 [1,2,11,6,0,7,10,8,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step166555 : Forces 13 101 12 [1,2,0,6,11,7,10,8,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step253643 : Forces 13 101 13 [1,2,0,6,0,7,10,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253644 : Forces 13 101 13 [1,2,12,6,0,7,10,8,11,0,4,5] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step253645 : Forces 13 101 13 [1,2,0,6,12,7,10,8,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step349440 : Forces 13 101 14 [1,2,0,6,0,7,10,8,11,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step349441 : Forces 13 101 14 [1,2,13,6,0,7,10,8,11,12,4,5] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step349442 : Forces 13 101 14 [1,2,0,6,13,7,10,8,11,12,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step253646 : Forces 13 101 13 [1,2,0,6,0,7,10,8,11,12,4,5] [] Required := by
  refine splitGap ?_ step349440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349441⟩, True.intro⟩, step349442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166556 : Forces 13 101 12 [1,2,0,6,0,7,10,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step253643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253644⟩, True.intro⟩, step253645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253647 : Forces 13 101 13 [1,2,0,6,0,7,10,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253648 : Forces 13 101 13 [1,2,12,6,0,7,10,8,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253649 : Forces 13 101 13 [1,2,0,6,12,7,10,8,0,11,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step253650 : Forces 13 101 13 [1,2,0,6,0,7,10,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166557 : Forces 13 101 12 [1,2,0,6,0,7,10,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step253647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253648⟩, True.intro⟩, step253649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101423 : Forces 13 101 11 [1,2,0,6,0,7,10,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step166553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166554⟩, True.intro⟩, step166555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166556⟩, step166557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166558 : Forces 13 101 12 [1,2,0,6,0,7,0,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166559 : Forces 13 101 12 [1,2,11,6,0,7,0,8,10,0,4,5] [] Required := by
  refine priced 10001 [(769,p 0xc96a49120e61e3148),(769,p 0xc96a49120e61a3148),(770,p 0x18a51120e61a3148)] ?_
  decide +kernel

theorem step166560 : Forces 13 101 12 [1,2,0,6,11,7,0,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step166561 : Forces 13 101 12 [1,2,0,6,0,7,11,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step253651 : Forces 13 101 13 [1,2,0,6,0,7,0,8,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step253652 : Forces 13 101 13 [1,2,12,6,0,7,0,8,10,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253653 : Forces 13 101 13 [1,2,0,6,12,7,0,8,10,11,4,5] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step253654 : Forces 13 101 13 [1,2,0,6,0,7,12,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step166562 : Forces 13 101 12 [1,2,0,6,0,7,0,8,10,11,4,5] [] Required := by
  refine splitGap ?_ step253651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253652⟩, True.intro⟩, step253653⟩, True.intro⟩, step253654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101424 : Forces 13 101 11 [1,2,0,6,0,7,0,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step166558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166559⟩, True.intro⟩, step166560⟩, True.intro⟩, step166561⟩, True.intro⟩, True.intro⟩, step166562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166563 : Forces 13 101 12 [1,2,0,6,0,7,0,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166564 : Forces 13 101 12 [1,2,11,6,0,7,0,8,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step253655 : Forces 13 101 13 [1,2,0,6,11,7,0,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step253656 : Forces 13 101 13 [1,2,12,6,11,7,0,8,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step253657 : Forces 13 101 13 [1,2,0,6,11,7,12,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step349443 : Forces 13 101 14 [1,2,0,6,11,7,0,8,12,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349444 : Forces 13 101 14 [1,2,13,6,11,7,0,8,12,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step349445 : Forces 13 101 14 [1,2,0,6,11,7,13,8,12,10,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step253658 : Forces 13 101 13 [1,2,0,6,11,7,0,8,12,10,4,5] [] Required := by
  refine splitGap ?_ step349443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166565 : Forces 13 101 12 [1,2,0,6,11,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step253655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253657⟩, True.intro⟩, step253658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166566 : Forces 13 101 12 [1,2,0,6,0,7,11,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166567 : Forces 13 101 12 [1,2,0,6,0,7,0,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101425 : Forces 13 101 11 [1,2,0,6,0,7,0,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step166563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166564⟩, True.intro⟩, step166565⟩, True.intro⟩, step166566⟩, True.intro⟩, step166567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51235 : Forces 13 101 10 [1,2,0,6,0,7,0,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101421⟩, True.intro⟩, step101422⟩, True.intro⟩, step101423⟩, True.intro⟩, step101424⟩, step101425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22778 : Forces 13 101 9 [1,2,0,6,0,7,0,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51235
  decide +kernel

theorem step101426 : Forces 13 101 11 [1,2,0,6,0,7,0,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101427 : Forces 13 101 11 [1,2,10,6,0,7,0,0,8,0,4,5] [] Required := by
  refine priced 9999 [(256,p 0x19314932992730f1ca40c51862883142),(770,p 0x3262924d320e61e3148),(1025,p 0x62944d11ce61a2948),(770,p 0x4210)] ?_
  decide +kernel

theorem step166568 : Forces 13 101 12 [1,2,0,6,10,7,0,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step166569 : Forces 13 101 12 [1,2,11,6,10,7,0,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step253659 : Forces 13 101 13 [1,2,0,6,10,7,11,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step253660 : Forces 13 101 13 [1,2,12,6,10,7,11,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step253661 : Forces 13 101 13 [1,2,0,6,10,7,11,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step253662 : Forces 13 101 13 [1,2,0,6,10,7,11,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166570 : Forces 13 101 12 [1,2,0,6,10,7,11,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step253659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253661⟩, True.intro⟩, step253662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253663 : Forces 13 101 13 [1,2,0,6,10,7,0,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step253664 : Forces 13 101 13 [1,2,12,6,10,7,0,11,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step253665 : Forces 13 101 13 [1,2,0,6,10,7,12,11,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step253666 : Forces 13 101 13 [1,2,0,6,10,7,0,11,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166571 : Forces 13 101 12 [1,2,0,6,10,7,0,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step253663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253665⟩, True.intro⟩, True.intro⟩, step253666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166572 : Forces 13 101 12 [1,2,0,6,10,7,0,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step101428 : Forces 13 101 11 [1,2,0,6,10,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166570⟩, step166571⟩, True.intro⟩, step166572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166573 : Forces 13 101 12 [1,2,0,6,0,7,10,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step166574 : Forces 13 101 12 [1,2,11,6,0,7,10,0,8,0,4,5] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step166575 : Forces 13 101 12 [1,2,0,6,11,7,10,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step253667 : Forces 13 101 13 [1,2,0,6,0,7,10,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253668 : Forces 13 101 13 [1,2,12,6,0,7,10,11,8,0,4,5] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step253669 : Forces 13 101 13 [1,2,0,6,12,7,10,11,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step253670 : Forces 13 101 13 [1,2,0,6,0,7,10,11,8,12,4,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step166576 : Forces 13 101 12 [1,2,0,6,0,7,10,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step253667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253668⟩, True.intro⟩, step253669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253671 : Forces 13 101 13 [1,2,0,6,0,7,10,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step253672 : Forces 13 101 13 [1,2,12,6,0,7,10,0,8,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step253673 : Forces 13 101 13 [1,2,0,6,12,7,10,0,8,11,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step253674 : Forces 13 101 13 [1,2,0,6,0,7,10,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step166577 : Forces 13 101 12 [1,2,0,6,0,7,10,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step253671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253672⟩, True.intro⟩, step253673⟩, True.intro⟩, True.intro⟩, step253674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101429 : Forces 13 101 11 [1,2,0,6,0,7,10,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step166573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166574⟩, True.intro⟩, step166575⟩, True.intro⟩, True.intro⟩, step166576⟩, True.intro⟩, step166577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166578 : Forces 13 101 12 [1,2,0,6,0,7,0,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166579 : Forces 13 101 12 [1,2,11,6,0,7,0,10,8,0,4,5] [] Required := by
  refine priced 10001 [(769,p 0xc96a49120e61e3148),(769,p 0xc96a49120e61a3148),(770,p 0x18a51120e61a3148)] ?_
  decide +kernel

theorem step166580 : Forces 13 101 12 [1,2,0,6,11,7,0,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step166581 : Forces 13 101 12 [1,2,0,6,0,7,11,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166582 : Forces 13 101 12 [1,2,0,6,0,7,0,10,8,11,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101430 : Forces 13 101 11 [1,2,0,6,0,7,0,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step166578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166579⟩, True.intro⟩, step166580⟩, True.intro⟩, step166581⟩, True.intro⟩, True.intro⟩, step166582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166583 : Forces 13 101 12 [1,2,0,6,0,7,0,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166584 : Forces 13 101 12 [1,2,11,6,0,7,0,0,8,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step166585 : Forces 13 101 12 [1,2,0,6,11,7,0,0,8,10,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step166586 : Forces 13 101 12 [1,2,0,6,0,7,11,0,8,10,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step166587 : Forces 13 101 12 [1,2,0,6,0,7,0,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101431 : Forces 13 101 11 [1,2,0,6,0,7,0,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step166583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166584⟩, True.intro⟩, step166585⟩, True.intro⟩, step166586⟩, step166587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51236 : Forces 13 101 10 [1,2,0,6,0,7,0,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101427⟩, True.intro⟩, step101428⟩, True.intro⟩, step101429⟩, step101430⟩, True.intro⟩, step101431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22779 : Forces 13 101 9 [1,2,0,6,0,7,0,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51236
  decide +kernel

theorem step101432 : Forces 13 101 11 [1,2,0,6,0,7,0,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step101433 : Forces 13 101 11 [1,2,10,6,0,7,0,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step101434 : Forces 13 101 11 [1,2,0,6,10,7,0,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step101435 : Forces 13 101 11 [1,2,0,6,0,7,10,0,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step166588 : Forces 13 101 12 [1,2,0,6,0,7,0,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166589 : Forces 13 101 12 [1,2,11,6,0,7,0,10,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step166590 : Forces 13 101 12 [1,2,0,6,11,7,0,10,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step349446 : Forces 13 101 14 [1,2,0,6,0,7,11,10,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step349447 : Forces 13 101 14 [1,2,13,6,0,7,11,10,0,8,4,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step404150 : Forces 13 101 15 [1,2,0,6,13,7,11,10,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404151 : Forces 13 101 15 [1,2,14,6,13,7,11,10,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404152 : Forces 13 101 15 [1,2,0,6,13,7,11,10,14,8,4,5] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step349448 : Forces 13 101 14 [1,2,0,6,13,7,11,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step404150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349449 : Forces 13 101 14 [1,2,0,6,0,7,11,10,13,8,4,5] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step253675 : Forces 13 101 13 [1,2,0,6,0,7,11,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step349446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349447⟩, True.intro⟩, step349448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166591 : Forces 13 101 12 [1,2,0,6,0,7,11,10,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step253675
  decide +kernel

theorem step166592 : Forces 13 101 12 [1,2,0,6,0,7,0,10,11,8,4,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101436 : Forces 13 101 11 [1,2,0,6,0,7,0,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step166588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166589⟩, True.intro⟩, step166590⟩, True.intro⟩, step166591⟩, True.intro⟩, step166592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101437 : Forces 13 101 11 [1,2,0,6,0,7,0,0,10,8,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x5511ce61a314824418820c2),(3333,p 0x44739c294a)] ?_
  decide +kernel

theorem step51237 : Forces 13 101 10 [1,2,0,6,0,7,0,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101433⟩, True.intro⟩, step101434⟩, True.intro⟩, step101435⟩, step101436⟩, step101437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22780 : Forces 13 101 9 [1,2,0,6,0,7,0,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51237
  decide +kernel

theorem step10624 : Forces 13 101 8 [1,2,0,6,0,7,0,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22775⟩, True.intro⟩, step22776⟩, True.intro⟩, step22777⟩, step22778⟩, step22779⟩, step22780⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
