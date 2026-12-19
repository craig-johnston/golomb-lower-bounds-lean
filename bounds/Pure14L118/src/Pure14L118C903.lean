import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11446 : Forces 14 118 9 [1,0,0,6,0,7,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc4472906962882),(2,p 0x1b6d529282641cc3c62904922082),(2,p 0x6d54c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39983 : Forces 14 118 11 [1,8,0,6,0,7,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step39984 : Forces 14 118 11 [1,8,10,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b65529282641cc3462902946)] ?_
  decide +kernel

theorem step39985 : Forces 14 118 11 [1,8,0,6,10,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(592,p 0x6db6cd4a0a92730839441c834618830c2),(132,p 0x6db5ca4a0992730839441c834518828c2),(197,p 0x6db54a4a0990730839439c82c418820c2),(197,p 0x36aa64a5044739818c6)] ?_
  decide +kernel

theorem step39986 : Forces 14 118 11 [1,8,0,6,0,7,10,4,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step76588 : Forces 14 118 12 [1,8,0,6,0,7,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step76589 : Forces 14 118 12 [1,8,11,6,0,7,0,4,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdb6529229482641cc3462902946),(1,p 0xdae529229482641cc3462902946)] ?_
  decide +kernel

theorem step76590 : Forces 14 118 12 [1,8,0,6,11,7,0,4,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520a92730939441c83c618830c2)] ?_
  decide +kernel

theorem step76591 : Forces 14 118 12 [1,8,0,6,0,7,11,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(261,p 0x36d9aa48d520528e29462649483c618830c2),(1043,p 0xdb6529229481e314824418820c2),(87,p 0x1b294a1a314824318818c2)] ?_
  decide +kernel

theorem step76592 : Forces 14 118 12 [1,8,0,6,0,7,0,4,10,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step76593 : Forces 14 118 12 [1,8,0,6,0,7,0,4,10,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step39987 : Forces 14 118 11 [1,8,0,6,0,7,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76589⟩, True.intro⟩, step76590⟩, True.intro⟩, step76591⟩, True.intro⟩, True.intro⟩, step76592⟩, step76593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39988 : Forces 14 118 11 [1,8,0,6,0,7,0,4,0,10,0,3,2] [] Required := by
  refine priced 9997 [(121,p 0x6cd5a8d9a941528e62641483c618830c2),(24,p 0x6cd5a8d9a941528e622414834618830c2),(217,p 0x6cd5a8d9a941524e622414834618830c2),(24,p 0x6cd5a8d9a941524e62241482c418820c2),(894,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step76594 : Forces 14 118 12 [1,8,0,6,0,7,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step76595 : Forces 14 118 12 [1,8,11,6,0,7,0,4,0,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6d529282641cc3c62902946),(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step76596 : Forces 14 118 12 [1,8,0,6,11,7,0,4,0,0,10,3,2] [] Required := by
  refine priced 10001 [(226,p 0x1b6cd4a0a94730939441c834618830c2),(451,p 0x1b6cc4a0992730839441c834618830c2),(75,p 0x1b5ca4a0992730839441c82c418820c2),(225,p 0x1b54a4a0990730839439c824418820c2)] ?_
  decide +kernel

theorem step76597 : Forces 14 118 12 [1,8,0,6,0,7,11,4,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step76598 : Forces 14 118 12 [1,8,0,6,0,7,0,4,11,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step76599 : Forces 14 118 12 [1,8,0,6,0,7,0,4,0,11,10,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9a941524e622414834518828c2),(454,p 0xa94941320e61e314824418820c2),(455,p 0xa94941120e61a314824418820c2),(454,p 0x739c294a)] ?_
  decide +kernel

theorem step39989 : Forces 14 118 11 [1,8,0,6,0,7,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step76594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76595⟩, True.intro⟩, step76596⟩, True.intro⟩, step76597⟩, True.intro⟩, step76598⟩, step76599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21426 : Forces 14 118 10 [1,8,0,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39984⟩, True.intro⟩, step39985⟩, True.intro⟩, step39986⟩, True.intro⟩, step39987⟩, step39988⟩, step39989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11447 : Forces 14 118 9 [1,8,0,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21426
  decide +kernel

theorem step11448 : Forces 14 118 9 [1,0,8,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0xdb6d9a941528e62641481ca31a3082),(230,p 0xdb6a94941320e61e314814a3122082),(460,p 0xdb6a94941320e61a314814a3122082),(230,p 0x6db54a4a0990730d18a4122082),(115,p 0x6d55494a0890730d14a4122082),(230,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step11449 : Forces 14 118 9 [1,0,0,6,8,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(189,p 0xdb6d96941524e610728839069a3082),(566,p 0xdb6d96941524e61072873906962882),(188,p 0xdb6c94941324e61072873906962882),(189,p 0xdaa4a5244739838a1082)] ?_
  decide +kernel

theorem step11450 : Forces 14 118 9 [1,0,0,6,0,7,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step11451 : Forces 14 118 9 [1,0,0,6,0,7,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xdb66a9235482a51cc4c829069a3082),(527,p 0xdb2529229482649cc3462904922082),(526,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step11452 : Forces 14 118 9 [1,0,0,6,0,7,0,4,0,8,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step21427 : Forces 14 118 10 [1,0,0,6,0,7,0,4,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc4472906962882),(2,p 0x6d529282641cc3c62904922082),(2,p 0x154c94a088e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step124508 : Forces 14 118 13 [1,9,0,6,0,7,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step124509 : Forces 14 118 13 [1,9,12,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a92941120e61a3148),(476,p 0x2a99294111ce61a2948),(476,p 0x2a992940839c314a),(1905,p 0x2a992940739c294a)] ?_
  decide +kernel

theorem step124510 : Forces 14 118 13 [1,9,0,6,12,7,0,4,0,0,8,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cd4a0992730839441c834618830c2),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step124511 : Forces 14 118 13 [1,9,0,6,0,7,12,4,0,0,8,3,2] [] Required := by
  refine priced 9997 [(333,p 0x1b6cd4a0524e252626414834518828c2),(1000,p 0xdaa4a5025271e314824418820c2),(667,p 0x2a992940529418c6)] ?_
  decide +kernel

theorem step171767 : Forces 14 118 15 [1,9,0,6,0,7,0,4,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step171768 : Forces 14 118 15 [1,9,14,6,0,7,0,4,12,0,8,3,2] [] Required := by
  refine priced 10005 [(455,p 0xd9aa48d520992731120a40c51852882942),(909,p 0xd94a49320e61a3148),(909,p 0x739c294a)] ?_
  decide +kernel

theorem step171769 : Forces 14 118 15 [1,9,0,6,14,7,0,4,12,0,8,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520a92730939441c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step179893 : Forces 14 118 16 [1,9,0,6,0,7,14,4,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179894 : Forces 14 118 16 [1,9,15,6,0,7,14,4,12,0,8,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step179895 : Forces 14 118 16 [1,9,0,6,15,7,14,4,12,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step179896 : Forces 14 118 16 [1,9,0,6,0,7,14,4,12,15,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step171770 : Forces 14 118 15 [1,9,0,6,0,7,14,4,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179894⟩, True.intro⟩, step179895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171771 : Forces 14 118 15 [1,9,0,6,0,7,0,4,12,14,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step156556 : Forces 14 118 14 [1,9,0,6,0,7,0,4,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step171767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171768⟩, True.intro⟩, step171769⟩, True.intro⟩, step171770⟩, True.intro⟩, True.intro⟩, step171771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124512 : Forces 14 118 13 [1,9,0,6,0,7,0,4,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step156556
  decide +kernel

theorem step124513 : Forces 14 118 13 [1,9,0,6,0,7,0,4,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a314824318818c2)] ?_
  decide +kernel

theorem step76600 : Forces 14 118 12 [1,9,0,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step124508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124509⟩, True.intro⟩, step124510⟩, True.intro⟩, step124511⟩, True.intro⟩, step124512⟩, step124513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39990 : Forces 14 118 11 [1,9,0,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step76600
  decide +kernel

theorem step21428 : Forces 14 118 10 [1,9,0,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step39990
  decide +kernel

theorem step21429 : Forces 14 118 10 [1,0,9,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine priced 40 [(5,p 0x36b94941324e61e314818a3122082),(1,p 0x36a92941120e61a314814a3122082),(1,p 0x4a521ce70a1082),(1,p 0x25290a1082)] ?_
  decide +kernel

theorem step21430 : Forces 14 118 10 [1,0,0,6,9,7,0,4,0,0,8,3,2] [] Required := by
  refine priced 10001 [(213,p 0x36d9a941524e612728939069a3082),(425,p 0x36d96941324e610728839069a3082),(213,p 0x36d96941324e61072883906962882),(213,p 0xaa64a5044839838a1082),(745,p 0xa1082)] ?_
  decide +kernel

theorem step21431 : Forces 14 118 10 [1,0,0,6,0,7,9,4,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step21432 : Forces 14 118 10 [1,0,0,6,0,7,0,4,9,0,8,3,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step21433 : Forces 14 118 10 [1,0,0,6,0,7,0,4,0,9,8,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1b31282a49cc4482906962882),(416,p 0x1929282649cc3c72905922082),(417,p 0x1525282641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11453 : Forces 14 118 9 [1,0,0,6,0,7,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step21427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21428⟩, step21429⟩, True.intro⟩, step21430⟩, True.intro⟩, step21431⟩, True.intro⟩, step21432⟩, step21433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4842 : Forces 14 118 8 [1,0,0,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11447⟩, step11448⟩, True.intro⟩, step11449⟩, True.intro⟩, step11450⟩, True.intro⟩, step11451⟩, step11452⟩, step11453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11454 : Forces 14 118 9 [1,0,0,6,0,0,7,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d281493934472906962882),(2,p 0x1b6d529281293913c62904922082),(2,p 0x36aa64a503c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39991 : Forces 14 118 11 [1,8,0,6,0,0,7,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step39992 : Forces 14 118 11 [1,8,10,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step39993 : Forces 14 118 11 [1,8,0,6,10,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x6db6cb4a0524e4c831441882c518828c2),(175,p 0x6db5ca4a0524e4c831441882c518828c2),(527,p 0x6db5ca4a0524e44831439882c518828c2),(526,p 0xdaa992940631818c6)] ?_
  decide +kernel

theorem step39994 : Forces 14 118 11 [1,8,0,6,0,10,7,4,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step39995 : Forces 14 118 11 [1,8,0,6,0,0,7,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x1b54a524796294824318818c2)] ?_
  decide +kernel

theorem step39996 : Forces 14 118 11 [1,8,0,6,0,0,7,4,0,10,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d96940a49c9a241482c518828c2),(454,p 0x6cd5a8a94940a49c89e31482c418820c2),(455,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step39997 : Forces 14 118 11 [1,8,0,6,0,0,7,4,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step21434 : Forces 14 118 10 [1,8,0,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39992⟩, True.intro⟩, step39993⟩, step39994⟩, True.intro⟩, True.intro⟩, step39995⟩, step39996⟩, step39997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11455 : Forces 14 118 9 [1,8,0,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21434
  decide +kernel

theorem step11456 : Forces 14 118 9 [1,0,8,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0xdb6d96940a49c9a2394818a3162882),(340,p 0xdb6a94940949c89e314814a3122082),(340,p 0x6db54a4a04a4e44f18a4122082),(243,p 0x6d55494a04a4e44d14a4122082),(97,p 0x36aa64a5034b14a4122082)] ?_
  decide +kernel

theorem step11457 : Forces 14 118 9 [1,0,0,6,8,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 100 [(4,p 0xdb6d96940a49c99062883106962882),(4,p 0xdb6d96940a49c99062873106962882),(2,p 0xdb6a94940949c89062873105962882),(2,p 0x1ab5894a438a1082),(1,p 0x316b0a1082),(7,p 0xa1082)] ?_
  decide +kernel

theorem step11458 : Forces 14 118 9 [1,0,0,6,0,8,7,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step11459 : Forces 14 118 9 [1,0,0,6,0,0,7,4,8,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11460 : Forces 14 118 9 [1,0,0,6,0,0,7,4,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d281493934472906962882),(1,p 0xd9ab51529281293913c62904922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step11461 : Forces 14 118 9 [1,0,0,6,0,0,7,4,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step4843 : Forces 14 118 8 [1,0,0,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11455⟩, step11456⟩, True.intro⟩, step11457⟩, step11458⟩, True.intro⟩, True.intro⟩, step11459⟩, step11460⟩, step11461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11462 : Forces 14 118 9 [1,0,0,6,0,0,0,4,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a905534472906962882),(2,p 0x1b6ca52452904d13c62904922082),(2,p 0xd94a5113c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39998 : Forces 14 118 11 [1,8,0,6,0,0,0,4,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step39999 : Forces 14 118 11 [1,8,10,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0x6db294914a41344d18a40a51852882942),(667,p 0x1b6ca52452904d13462902946),(333,p 0x1b5ca52452904d13462902946),(667,p 0x1b5ca52452904d13452902946)] ?_
  decide +kernel

theorem step40000 : Forces 14 118 11 [1,8,0,6,10,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10003 [(291,p 0x6db35491aa4154c9314418834618830c2),(407,p 0x6db35491aa4154c9314418834518828c2),(116,p 0x6d9294914a41344731431882c518828c2),(349,p 0x1b294a22318c24318818c2)] ?_
  decide +kernel

theorem step40001 : Forces 14 118 11 [1,8,0,6,0,10,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(91,p 0x6db35491aa41524e626414834618830c2),(364,p 0x6db35491aa41524e626414834518828c2),(90,p 0x6db35491aa41524e622394834518828c2),(728,p 0x6d7294914a41320e61a314824418820c2),(545,p 0x5ad6)] ?_
  decide +kernel

theorem step40002 : Forces 14 118 11 [1,8,0,6,0,0,10,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x1b54a524796294824318818c2)] ?_
  decide +kernel

theorem step40003 : Forces 14 118 11 [1,8,0,6,0,0,0,4,7,10,0,3,2] [] Required := by
  refine priced 196 [(5,p 0x6cd5a86ad235682aaa6414834618830c2),(3,p 0x6cd5a86ad235682aaa6414834518828c2),(4,p 0x6cd5a86ad235682a9a2314834518828c2),(6,p 0x1b356a2a89a31482c418820c2),(4,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step40004 : Forces 14 118 11 [1,8,0,6,0,0,0,4,7,0,10,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a9235482a9a231482c518828c2),(1539,p 0x1134529418c6),(1538,p 0x34529418c6)] ?_
  decide +kernel

theorem step21435 : Forces 14 118 10 [1,8,0,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step39998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39999⟩, True.intro⟩, step40000⟩, step40001⟩, step40002⟩, True.intro⟩, True.intro⟩, step40003⟩, step40004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11463 : Forces 14 118 9 [1,8,0,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21435
  decide +kernel

theorem step11464 : Forces 14 118 9 [1,0,8,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10003 [(560,p 0xdb66a922d482a9a2394818a3162882),(130,p 0xdb66a922d482a99e314818a3162882),(517,p 0xdae529229482689a294814a3122082),(259,p 0x36529444f18a50e1882),(86,p 0xd94a50d14a50e1882)] ?_
  decide +kernel

theorem step11465 : Forces 14 118 9 [1,0,0,6,8,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(139,p 0xdb66a9235482a992628931079a3082),(8,p 0xdb66a9231482a990628831069a3082),(726,p 0xdb66a922d482a99062873106962882),(8,p 0xdb66a922d482699062873106962882),(31,p 0xd94a5133463145922082),(270,p 0x6ad644631848a1082)] ?_
  decide +kernel

theorem step11466 : Forces 14 118 9 [1,0,0,6,0,8,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0xdb66a9235482a51cc4c829069a3082),(527,p 0xdb2529229482649cc3462904922082),(526,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step11467 : Forces 14 118 9 [1,0,0,6,0,0,8,4,7,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11468 : Forces 14 118 9 [1,0,0,6,0,0,0,4,7,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0xd9ab50d5a462d05534482906962882),(416,p 0x6cd5a862d24d33c72905922082),(417,p 0x3662d44d13462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step11469 : Forces 14 118 9 [1,0,0,6,0,0,0,4,7,0,8,3,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step4844 : Forces 14 118 8 [1,0,0,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11463⟩, step11464⟩, True.intro⟩, step11465⟩, step11466⟩, step11467⟩, True.intro⟩, True.intro⟩, step11468⟩, step11469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4845 : Forces 14 118 8 [1,0,0,6,0,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(99,p 0x1b356a366a505d54c829069a3082),(99,p 0x1b356a366a505d54482906962882),(149,p 0x1b356a366a505554482906962882),(49,p 0x1b356a366a505534472906962882),(792,p 0x1b356a2a52504d13c62905922082),(50,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step4846 : Forces 14 118 8 [1,0,0,6,0,0,0,4,0,0,7,3,2] [] Required := by
  refine priced 10000 [(446,p 0xdb66a505534482906962882),(358,p 0xdaa4a504d13462905922082),(446,p 0xdaa4a504d13462904922082),(89,p 0xaa64a5044f34529048a1082),(90,p 0xaa64a5044d2c529048a1082),(625,p 0x4a523cd14a50a1082)] ?_
  decide +kernel

theorem step4847 : Forces 14 118 8 [1,0,0,0,6,0,0,4,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5055320c51e6962882),(2,p 0x36daa52504d11cc51a4922082),(2,p 0x36aa64a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21436 : Forces 14 118 10 [1,7,0,0,6,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step40005 : Forces 14 118 11 [1,7,9,0,6,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step40006 : Forces 14 118 11 [1,7,9,10,6,0,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step40007 : Forces 14 118 11 [1,7,9,0,6,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step76601 : Forces 14 118 12 [1,7,9,0,6,0,10,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step76602 : Forces 14 118 12 [1,7,9,11,6,0,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step76603 : Forces 14 118 12 [1,7,9,0,6,11,10,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step124514 : Forces 14 118 13 [1,7,9,0,6,0,10,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step124515 : Forces 14 118 13 [1,7,9,12,6,0,10,4,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step124516 : Forces 14 118 13 [1,7,9,0,6,12,10,4,11,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step156557 : Forces 14 118 14 [1,7,9,0,6,0,10,4,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step156558 : Forces 14 118 14 [1,7,9,13,6,0,10,4,11,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step156559 : Forces 14 118 14 [1,7,9,0,6,13,10,4,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156560 : Forces 14 118 14 [1,7,9,0,6,0,10,4,11,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124517 : Forces 14 118 13 [1,7,9,0,6,0,10,4,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step156557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156558⟩, True.intro⟩, step156559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124518 : Forces 14 118 13 [1,7,9,0,6,0,10,4,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76604 : Forces 14 118 12 [1,7,9,0,6,0,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step124514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124515⟩, True.intro⟩, step124516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124517⟩, step124518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124519 : Forces 14 118 13 [1,7,9,0,6,0,10,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124520 : Forces 14 118 13 [1,7,9,12,6,0,10,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156561 : Forces 14 118 14 [1,7,9,0,6,12,10,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156562 : Forces 14 118 14 [1,7,9,13,6,12,10,4,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step156563 : Forces 14 118 14 [1,7,9,0,6,12,10,4,13,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step156564 : Forces 14 118 14 [1,7,9,0,6,12,10,4,0,11,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step124521 : Forces 14 118 13 [1,7,9,0,6,12,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step156561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156563⟩, True.intro⟩, step156564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124522 : Forces 14 118 13 [1,7,9,0,6,0,10,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124523 : Forces 14 118 13 [1,7,9,0,6,0,10,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76605 : Forces 14 118 12 [1,7,9,0,6,0,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step124519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124520⟩, True.intro⟩, step124521⟩, True.intro⟩, True.intro⟩, step124522⟩, True.intro⟩, step124523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76606 : Forces 14 118 12 [1,7,9,0,6,0,10,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40008 : Forces 14 118 11 [1,7,9,0,6,0,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76602⟩, True.intro⟩, step76603⟩, True.intro⟩, True.intro⟩, step76604⟩, step76605⟩, step76606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76607 : Forces 14 118 12 [1,7,9,0,6,0,0,4,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step76608 : Forces 14 118 12 [1,7,9,11,6,0,0,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step76609 : Forces 14 118 12 [1,7,9,0,6,11,0,4,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step124524 : Forces 14 118 13 [1,7,9,0,6,0,11,4,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step124525 : Forces 14 118 13 [1,7,9,12,6,0,11,4,10,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step156565 : Forces 14 118 14 [1,7,9,0,6,12,11,4,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step156566 : Forces 14 118 14 [1,7,9,13,6,12,11,4,10,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step156567 : Forces 14 118 14 [1,7,9,0,6,12,11,4,10,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156568 : Forces 14 118 14 [1,7,9,0,6,12,11,4,10,0,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step124526 : Forces 14 118 13 [1,7,9,0,6,12,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step156565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156567⟩, step156568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156569 : Forces 14 118 14 [1,7,9,0,6,0,11,4,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step156570 : Forces 14 118 14 [1,7,9,13,6,0,11,4,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step156571 : Forces 14 118 14 [1,7,9,0,6,13,11,4,10,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a088c41852082902)] ?_
  decide +kernel

theorem step156572 : Forces 14 118 14 [1,7,9,0,6,0,11,4,10,12,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124527 : Forces 14 118 13 [1,7,9,0,6,0,11,4,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step156569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156570⟩, True.intro⟩, step156571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124528 : Forces 14 118 13 [1,7,9,0,6,0,11,4,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76610 : Forces 14 118 12 [1,7,9,0,6,0,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step124524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124525⟩, True.intro⟩, step124526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124527⟩, step124528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76611 : Forces 14 118 12 [1,7,9,0,6,0,0,4,10,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x366ad4356918b4154c931478c41852082902)] ?_
  decide +kernel

theorem step76612 : Forces 14 118 12 [1,7,9,0,6,0,0,4,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40009 : Forces 14 118 11 [1,7,9,0,6,0,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step76607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76608⟩, True.intro⟩, step76609⟩, step76610⟩, True.intro⟩, True.intro⟩, step76611⟩, step76612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76613 : Forces 14 118 12 [1,7,9,0,6,0,0,4,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step76614 : Forces 14 118 12 [1,7,9,11,6,0,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step76615 : Forces 14 118 12 [1,7,9,0,6,11,0,4,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step124529 : Forces 14 118 13 [1,7,9,0,6,0,11,4,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step124530 : Forces 14 118 13 [1,7,9,12,6,0,11,4,0,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x366ad454a4a0524e4c83143188),(555,p 0x366ad454a4a0524e4473143188),(556,p 0x1b356a2a5250252722318a)] ?_
  decide +kernel

theorem step156573 : Forces 14 118 14 [1,7,9,0,6,12,11,4,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step156574 : Forces 14 118 14 [1,7,9,13,6,12,11,4,0,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step156575 : Forces 14 118 14 [1,7,9,0,6,12,11,4,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156576 : Forces 14 118 14 [1,7,9,0,6,12,11,4,0,10,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step124531 : Forces 14 118 13 [1,7,9,0,6,12,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step156573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156575⟩, True.intro⟩, step156576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124532 : Forces 14 118 13 [1,7,9,0,6,0,11,4,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step124533 : Forces 14 118 13 [1,7,9,0,6,0,11,4,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step76616 : Forces 14 118 12 [1,7,9,0,6,0,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step124529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124530⟩, True.intro⟩, step124531⟩, True.intro⟩, True.intro⟩, step124532⟩, True.intro⟩, step124533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76617 : Forces 14 118 12 [1,7,9,0,6,0,0,4,11,10,0,3,2] [] Required := by
  refine priced 10003 [(149,p 0x366ad435691ab41554931488c41862083102),(597,p 0x366ad435691ab4154c931478c41852082902),(150,p 0x1b356a16b4954c831468a41852082902)] ?_
  decide +kernel

theorem step76618 : Forces 14 118 12 [1,7,9,0,6,0,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step40010 : Forces 14 118 11 [1,7,9,0,6,0,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step76613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76614⟩, True.intro⟩, step76615⟩, step76616⟩, True.intro⟩, step76617⟩, True.intro⟩, step76618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40011 : Forces 14 118 11 [1,7,9,0,6,0,0,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(1667,p 0xca64a5044d18c5162106),(1666,p 0x2e99294113463142908),(1667,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step21437 : Forces 14 118 10 [1,7,9,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step40005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40006⟩, True.intro⟩, step40007⟩, step40008⟩, True.intro⟩, step40009⟩, step40010⟩, step40011⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
