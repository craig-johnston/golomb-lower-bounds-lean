import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89866 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step89867 : Forces 17 181 15 [1,3,14,0,0,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step112615 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step112616 : Forces 17 181 16 [1,3,15,14,0,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step142481 : Forces 17 181 17 [1,3,0,14,15,0,10,9,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142482 : Forces 17 181 17 [1,3,16,14,15,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165574 : Forces 17 181 18 [1,3,0,14,15,16,10,9,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165575 : Forces 17 181 18 [1,3,17,14,15,16,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165576 : Forces 17 181 18 [1,3,0,14,15,16,10,9,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165577 : Forces 17 181 18 [1,3,0,14,15,16,10,9,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step165578 : Forces 17 181 18 [1,3,0,14,15,16,10,9,0,8,12,0,17,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x10a0c590628c96940b49c524c34618830c2),(1111,p 0x74c62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step142483 : Forces 17 181 17 [1,3,0,14,15,16,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165576⟩, True.intro⟩, True.intro⟩, step165577⟩, step165578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142484 : Forces 17 181 17 [1,3,0,14,15,0,10,9,16,8,12,0,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x4309ec58d62863124c831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(1112,p 0xc630318c)] ?_
  decide +kernel

theorem step165579 : Forces 17 181 18 [1,3,0,14,15,0,10,9,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165580 : Forces 17 181 18 [1,3,17,14,15,0,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165581 : Forces 17 181 18 [1,3,0,14,15,17,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step165582 : Forces 17 181 18 [1,3,0,14,15,0,10,9,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step165583 : Forces 17 181 18 [1,3,0,14,15,0,10,9,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step142485 : Forces 17 181 17 [1,3,0,14,15,0,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165580⟩, True.intro⟩, True.intro⟩, step165581⟩, True.intro⟩, True.intro⟩, step165582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142486 : Forces 17 181 17 [1,3,0,14,15,0,10,9,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112617 : Forces 17 181 16 [1,3,0,14,15,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142482⟩, True.intro⟩, True.intro⟩, step142483⟩, True.intro⟩, True.intro⟩, step142484⟩, True.intro⟩, True.intro⟩, step142485⟩, step142486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142487 : Forces 17 181 17 [1,3,0,14,0,15,10,9,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step142488 : Forces 17 181 17 [1,3,16,14,0,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165584 : Forces 17 181 18 [1,3,0,14,16,15,10,9,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165585 : Forces 17 181 18 [1,3,17,14,16,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165586 : Forces 17 181 18 [1,3,0,14,16,15,10,9,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step175049 : Forces 17 181 19 [1,3,0,14,16,15,10,9,0,8,12,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175050 : Forces 17 181 19 [1,3,18,14,16,15,10,9,0,8,12,17,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a52)] ?_
  decide +kernel

theorem step175051 : Forces 17 181 19 [1,3,0,14,16,15,10,9,18,8,12,17,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step175052 : Forces 17 181 19 [1,3,0,14,16,15,10,9,0,8,12,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step165587 : Forces 17 181 18 [1,3,0,14,16,15,10,9,0,8,12,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165588 : Forces 17 181 18 [1,3,0,14,16,15,10,9,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142489 : Forces 17 181 17 [1,3,0,14,16,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165586⟩, True.intro⟩, True.intro⟩, step165587⟩, step165588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142490 : Forces 17 181 17 [1,3,0,14,0,15,10,9,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step142491 : Forces 17 181 17 [1,3,0,14,0,15,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x10a0d6106ac835464c4a05a4e292622414834618830c2),(953,p 0x2135ac2e525025271e294824418820c2),(159,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142492 : Forces 17 181 17 [1,3,0,14,0,15,10,9,0,8,12,0,16,6,5,2] [] Required := by
  refine priced 9997 [(312,p 0x85062c831464c4a05a4e292626414834618830c2),(313,p 0x3a6316318a2e525025271e314824418820c2),(625,p 0xd98c59525281a294824318818c2),(625,p 0xc98c59525281a29481c318818c2)] ?_
  decide +kernel

theorem step112618 : Forces 17 181 16 [1,3,0,14,0,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142488⟩, True.intro⟩, step142489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142490⟩, True.intro⟩, True.intro⟩, step142491⟩, step142492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112619 : Forces 17 181 16 [1,3,0,14,0,0,10,9,15,8,12,0,0,6,5,2] [] Required := by
  refine priced 10001 [(222,p 0x8613d8b1ac50c6249a239482c518828c2),(445,p 0x861358b18c50c6249a239482c518828c2),(333,p 0x42d98c58c62889e314824418820c2),(333,p 0x42d98c58c62889a294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step112620 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 10003 [(556,p 0x2141ac1ed58d6a8c96940b49c9a239482c518828c2),(555,p 0x84d6b0b94940949c89e294824418820c2),(556,p 0x6b5a25291a294a1c318818c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step112621 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a5234529418c6)] ?_
  decide +kernel

theorem step89868 : Forces 17 181 15 [1,3,0,14,0,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112616⟩, True.intro⟩, step112617⟩, step112618⟩, True.intro⟩, True.intro⟩, step112619⟩, True.intro⟩, True.intro⟩, step112620⟩, step112621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112622 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112623 : Forces 17 181 16 [1,3,15,0,14,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step142493 : Forces 17 181 17 [1,3,0,15,14,0,10,9,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step142494 : Forces 17 181 17 [1,3,16,15,14,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165589 : Forces 17 181 18 [1,3,0,15,14,16,10,9,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165590 : Forces 17 181 18 [1,3,17,15,14,16,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165591 : Forces 17 181 18 [1,3,0,15,14,16,10,9,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165592 : Forces 17 181 18 [1,3,0,15,14,16,10,9,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step165593 : Forces 17 181 18 [1,3,0,15,14,16,10,9,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step142495 : Forces 17 181 17 [1,3,0,15,14,16,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165591⟩, True.intro⟩, True.intro⟩, step165592⟩, step165593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142496 : Forces 17 181 17 [1,3,0,15,14,0,10,9,16,8,12,0,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x4309ec58d62863124c831439882c518828c2),(1111,p 0x10b66316318a22398a24418820c2),(1112,p 0xc630318c)] ?_
  decide +kernel

theorem step165594 : Forces 17 181 18 [1,3,0,15,14,0,10,9,0,8,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165595 : Forces 17 181 18 [1,3,17,15,14,0,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step165596 : Forces 17 181 18 [1,3,0,15,14,17,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step165597 : Forces 17 181 18 [1,3,0,15,14,0,10,9,17,8,12,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step165598 : Forces 17 181 18 [1,3,0,15,14,0,10,9,0,8,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step142497 : Forces 17 181 17 [1,3,0,15,14,0,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165595⟩, True.intro⟩, True.intro⟩, step165596⟩, True.intro⟩, True.intro⟩, step165597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142498 : Forces 17 181 17 [1,3,0,15,14,0,10,9,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112624 : Forces 17 181 16 [1,3,0,15,14,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142494⟩, True.intro⟩, True.intro⟩, step142495⟩, True.intro⟩, True.intro⟩, step142496⟩, True.intro⟩, True.intro⟩, step142497⟩, step142498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142499 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,8,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142500 : Forces 17 181 17 [1,3,16,0,14,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step165599 : Forces 17 181 18 [1,3,0,16,14,15,10,9,0,8,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step165600 : Forces 17 181 18 [1,3,17,16,14,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step165601 : Forces 17 181 18 [1,3,0,16,14,15,10,9,17,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165602 : Forces 17 181 18 [1,3,0,16,14,15,10,9,0,8,12,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step165603 : Forces 17 181 18 [1,3,0,16,14,15,10,9,0,8,12,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142501 : Forces 17 181 17 [1,3,0,16,14,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step165599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165601⟩, True.intro⟩, True.intro⟩, step165602⟩, step165603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142502 : Forces 17 181 17 [1,3,0,0,14,15,10,9,16,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step142503 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,8,12,16,0,6,5,2] [] Required := by
  refine priced 9999 [(377,p 0x10a0d6106ac835464c4a0624e2d261492913c618830c2),(189,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(943,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step142504 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,8,12,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112625 : Forces 17 181 16 [1,3,0,0,14,15,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142500⟩, step142501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142502⟩, True.intro⟩, True.intro⟩, step142503⟩, step142504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112626 : Forces 17 181 16 [1,3,0,0,14,0,10,9,15,8,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step112627 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(345,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(345,p 0x2141ac1cd58d6a8c96940b49c990628f2c518828c2),(689,p 0x6b5a25290c63091c318818c2),(690,p 0x4a5218c61218c6),(345,p 0x63182108)] ?_
  decide +kernel

theorem step112628 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step89869 : Forces 17 181 15 [1,3,0,0,14,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112623⟩, step112624⟩, True.intro⟩, step112625⟩, True.intro⟩, True.intro⟩, step112626⟩, True.intro⟩, True.intro⟩, step112627⟩, step112628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89870 : Forces 17 181 15 [1,3,0,0,0,14,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x430a0c590628c98940b49c524c4d134618830c2),(741,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(370,p 0x6cc6304a522c91c318818c2),(371,p 0x318c162108),(370,p 0x162108)] ?_
  decide +kernel

theorem step89871 : Forces 17 181 15 [1,3,0,0,0,0,10,9,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step89872 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x4283583dab1ad5192d2816939344f2c518828c2),(769,p 0x35ad12948f2c91c318818c2),(770,p 0x25291a59218c6),(769,p 0x6962108)] ?_
  decide +kernel

theorem step89873 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71612 : Forces 17 181 14 [1,3,0,0,0,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89867⟩, step89868⟩, step89869⟩, step89870⟩, True.intro⟩, True.intro⟩, step89871⟩, True.intro⟩, True.intro⟩, step89872⟩, step89873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53375 : Forces 17 181 13 [1,3,0,0,0,0,10,9,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71612
  decide +kernel

theorem step89874 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step89875 : Forces 17 181 15 [1,3,14,0,0,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step112629 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step112630 : Forces 17 181 16 [1,3,15,14,0,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step112631 : Forces 17 181 16 [1,3,0,14,15,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(370,p 0x2141ac3662d45ca4a0524e44831431882c518828c2),(741,p 0xb5ac318c)] ?_
  decide +kernel

theorem step112632 : Forces 17 181 16 [1,3,0,14,0,15,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(741,p 0x109cd619316a2e525025271e294824418820c2),(370,p 0x109cd619316a2a525025271e294824418820c2),(1852,p 0xb5ac294a)] ?_
  decide +kernel

theorem step112633 : Forces 17 181 16 [1,3,0,14,0,0,10,9,15,8,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(666,p 0x84e6b0c98b50b5a489e294824418820c2),(667,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step142505 : Forces 17 181 17 [1,3,0,14,0,0,10,9,0,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step142506 : Forces 17 181 17 [1,3,16,14,0,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step165604 : Forces 17 181 18 [1,3,0,14,16,0,10,9,0,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165605 : Forces 17 181 18 [1,3,17,14,16,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step165606 : Forces 17 181 18 [1,3,0,14,16,17,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step165607 : Forces 17 181 18 [1,3,0,14,16,0,10,9,17,8,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b564c831439882c518828c2)] ?_
  decide +kernel

theorem step165608 : Forces 17 181 18 [1,3,0,14,16,0,10,9,0,8,15,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142507 : Forces 17 181 17 [1,3,0,14,16,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step165604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165605⟩, True.intro⟩, True.intro⟩, step165606⟩, True.intro⟩, True.intro⟩, step165607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142508 : Forces 17 181 17 [1,3,0,14,0,16,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step142509 : Forces 17 181 17 [1,3,0,14,0,0,10,9,16,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step142510 : Forces 17 181 17 [1,3,0,14,0,0,10,9,0,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112634 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step142505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142506⟩, True.intro⟩, step142507⟩, step142508⟩, True.intro⟩, True.intro⟩, step142509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112635 : Forces 17 181 16 [1,3,0,14,0,0,10,9,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step89876 : Forces 17 181 15 [1,3,0,14,0,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112630⟩, True.intro⟩, step112631⟩, step112632⟩, True.intro⟩, True.intro⟩, step112633⟩, True.intro⟩, step112634⟩, True.intro⟩, step112635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112636 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112637 : Forces 17 181 16 [1,3,15,0,14,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step112638 : Forces 17 181 16 [1,3,0,15,14,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(370,p 0x2141ac3662d45ca4a0524e44831431882c518828c2),(741,p 0xb5ac318c)] ?_
  decide +kernel

theorem step142511 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142512 : Forces 17 181 17 [1,3,16,0,14,15,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step142513 : Forces 17 181 17 [1,3,0,16,14,15,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step142514 : Forces 17 181 17 [1,3,0,0,14,15,10,9,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step165609 : Forces 17 181 18 [1,3,0,0,14,15,10,9,0,8,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165610 : Forces 17 181 18 [1,3,17,0,14,15,10,9,0,8,16,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step175053 : Forces 17 181 19 [1,3,0,17,14,15,10,9,0,8,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175054 : Forces 17 181 19 [1,3,18,17,14,15,10,9,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 39 ?_
  decide +kernel

theorem step175055 : Forces 17 181 19 [1,3,0,17,14,15,10,9,18,8,16,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073562c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175056 : Forces 17 181 19 [1,3,0,17,14,15,10,9,0,8,16,12,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165611 : Forces 17 181 18 [1,3,0,17,14,15,10,9,0,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step175053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165612 : Forces 17 181 18 [1,3,0,0,14,15,10,9,17,8,16,12,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step165613 : Forces 17 181 18 [1,3,0,0,14,15,10,9,0,8,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step142515 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step165609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165610⟩, step165611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142516 : Forces 17 181 17 [1,3,0,0,14,15,10,9,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112639 : Forces 17 181 16 [1,3,0,0,14,15,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step142511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142512⟩, step142513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142514⟩, True.intro⟩, step142515⟩, True.intro⟩, step142516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112640 : Forces 17 181 16 [1,3,0,0,14,0,10,9,15,8,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step142517 : Forces 17 181 17 [1,3,0,0,14,0,10,9,0,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step142518 : Forces 17 181 17 [1,3,16,0,14,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step165614 : Forces 17 181 18 [1,3,0,16,14,0,10,9,0,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step165615 : Forces 17 181 18 [1,3,17,16,14,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step165616 : Forces 17 181 18 [1,3,0,16,14,17,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step165617 : Forces 17 181 18 [1,3,0,16,14,0,10,9,17,8,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b564c831439882c518828c2)] ?_
  decide +kernel

theorem step165618 : Forces 17 181 18 [1,3,0,16,14,0,10,9,0,8,15,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142519 : Forces 17 181 17 [1,3,0,16,14,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step165614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165615⟩, True.intro⟩, True.intro⟩, step165616⟩, True.intro⟩, True.intro⟩, step165617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142520 : Forces 17 181 17 [1,3,0,0,14,16,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step142521 : Forces 17 181 17 [1,3,0,0,14,0,10,9,16,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step142522 : Forces 17 181 17 [1,3,0,0,14,0,10,9,0,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112641 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step142517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142518⟩, step142519⟩, True.intro⟩, step142520⟩, True.intro⟩, True.intro⟩, step142521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112642 : Forces 17 181 16 [1,3,0,0,14,0,10,9,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89877 : Forces 17 181 15 [1,3,0,0,14,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112637⟩, step112638⟩, True.intro⟩, step112639⟩, True.intro⟩, True.intro⟩, step112640⟩, True.intro⟩, step112641⟩, True.intro⟩, step112642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112643 : Forces 17 181 16 [1,3,0,0,0,14,10,9,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step112644 : Forces 17 181 16 [1,3,15,0,0,14,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step112645 : Forces 17 181 16 [1,3,0,15,0,14,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(741,p 0x109cd619316a2e525025271e294824418820c2),(370,p 0x109cd619316a2a525025271e294824418820c2),(1852,p 0xb5ac294a)] ?_
  decide +kernel

theorem step142523 : Forces 17 181 17 [1,3,0,0,15,14,10,9,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142524 : Forces 17 181 17 [1,3,16,0,15,14,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step165619 : Forces 17 181 18 [1,3,0,16,15,14,10,9,0,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165620 : Forces 17 181 18 [1,3,17,16,15,14,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step165621 : Forces 17 181 18 [1,3,0,16,15,14,10,9,17,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42735864c5a85ad224418820c2),(1666,p 0x5ad6)] ?_
  decide +kernel

theorem step165622 : Forces 17 181 18 [1,3,0,16,15,14,10,9,0,8,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step165623 : Forces 17 181 18 [1,3,0,16,15,14,10,9,0,8,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step142525 : Forces 17 181 17 [1,3,0,16,15,14,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step165619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165621⟩, True.intro⟩, step165622⟩, True.intro⟩, step165623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142526 : Forces 17 181 17 [1,3,0,0,15,14,10,9,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step142527 : Forces 17 181 17 [1,3,0,0,15,14,10,9,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step142528 : Forces 17 181 17 [1,3,0,0,15,14,10,9,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112646 : Forces 17 181 16 [1,3,0,0,15,14,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step142523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142524⟩, step142525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142526⟩, True.intro⟩, step142527⟩, True.intro⟩, step142528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112647 : Forces 17 181 16 [1,3,0,0,0,14,10,9,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step142529 : Forces 17 181 17 [1,3,0,0,0,14,10,9,0,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step142530 : Forces 17 181 17 [1,3,16,0,0,14,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step142531 : Forces 17 181 17 [1,3,0,16,0,14,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step165624 : Forces 17 181 18 [1,3,0,0,16,14,10,9,0,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165625 : Forces 17 181 18 [1,3,17,0,16,14,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step165626 : Forces 17 181 18 [1,3,0,17,16,14,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step165627 : Forces 17 181 18 [1,3,0,0,16,14,10,9,17,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 40 ?_
  decide +kernel

theorem step165628 : Forces 17 181 18 [1,3,0,0,16,14,10,9,0,8,15,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step142532 : Forces 17 181 17 [1,3,0,0,16,14,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step165624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165625⟩, step165626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142533 : Forces 17 181 17 [1,3,0,0,0,14,10,9,16,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step142534 : Forces 17 181 17 [1,3,0,0,0,14,10,9,0,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step112648 : Forces 17 181 16 [1,3,0,0,0,14,10,9,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step142529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142530⟩, step142531⟩, step142532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112649 : Forces 17 181 16 [1,3,0,0,0,14,10,9,0,8,0,12,15,6,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step89878 : Forces 17 181 15 [1,3,0,0,0,14,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step112643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112644⟩, step112645⟩, step112646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112647⟩, True.intro⟩, step112648⟩, True.intro⟩, step112649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89879 : Forces 17 181 15 [1,3,0,0,0,0,10,9,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a16b4913cb24418820c2),(1666,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step89880 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step89881 : Forces 17 181 15 [1,3,0,0,0,0,10,9,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71613 : Forces 17 181 14 [1,3,0,0,0,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89875⟩, step89876⟩, step89877⟩, step89878⟩, True.intro⟩, True.intro⟩, step89879⟩, True.intro⟩, step89880⟩, True.intro⟩, step89881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53376 : Forces 17 181 13 [1,3,0,0,0,0,10,9,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71613
  decide +kernel

theorem step53377 : Forces 17 181 13 [1,3,0,0,0,0,10,9,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 10002 [(163,p 0x4309cb5192d281693954d134518828c2),(325,p 0x42e9ab5192d2814939344f34518828c2),(162,p 0x42e9ab5192d2814939344f2c518828c2),(163,p 0x42d98b5172d2814939344f24418820c2),(163,p 0x6592d6a14948f3491c318818c2),(731,p 0x192d6b12948d2c91c318818c2),(488,p 0x16b5894a46962108)] ?_
  decide +kernel

theorem step11959 : Forces 17 181 11 [1,3,0,0,0,0,0,9,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(370,p 0x10c309ab50c5a462d05d54cf34618830c2),(410,p 0x10c2d98b50c5a45ad055544d2c518828c2),(35,p 0x10c2d98b50c5a45ad04d134d2c418820c2),(65,p 0x10b6c98b50b5a45ad04cf34d2c418820c2),(9,p 0x10b6c98b50b5a45ad04cf34d24418820c2),(26,p 0x10b6c96b50b5a45ad04cf34d24418820c2),(74,p 0x10b6c96b50b5a45ad04cf34b24418820c2),(48,p 0x85964b5a85ad244d34b1c318818c2),(124,p 0xdb25ad63cd2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
