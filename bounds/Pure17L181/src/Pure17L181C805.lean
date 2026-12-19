import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27151 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c283166d931281693954cf34618830c2),(4,p 0x10c283166d92d2816939544f34618830c2),(12,p 0x10c273166d92d2814939344f34518828c2),(8,p 0x10b6631665729281293913cb24418820c2),(4,p 0x1b64c62cb94948f3491c318818c2),(2,p 0x6cc630a92948d2c91c318818c2)] ?_
  decide +kernel

theorem step27152 : Forces 17 181 12 [1,3,11,0,0,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step49611 : Forces 17 181 13 [1,3,0,11,0,0,9,10,0,0,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step49612 : Forces 17 181 13 [1,3,12,11,0,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step49613 : Forces 17 181 13 [1,3,0,11,12,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(135,p 0x430a0c59b64c4a05a4e4c931441883c618830c2),(270,p 0x430a0c59b64b4a05a4e4c8314418834518828c2),(271,p 0x4309cc59964b4a05a4e4c8314398834518828c2),(270,p 0x42e9ac5995cb4a0524e44831439882c518828c2),(135,p 0xdb263165c94a4318c1c318818c2),(270,p 0x5294)] ?_
  decide +kernel

theorem step49614 : Forces 17 181 13 [1,3,0,11,0,12,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(182,p 0x430a0c59d64c4a05a4e29262641483c618830c2),(363,p 0x430a0c59b64c4a05a4e292622414834618830c2),(182,p 0x216cc62ccae4a5025271e314824418820c2),(364,p 0x216cc62ccae4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step49615 : Forces 17 181 13 [1,3,0,11,0,0,9,10,12,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(75,p 0x430a0c599314916a40b51c9a2394834518828c2),(827,p 0x4309cc599314916a40b51c9a239482c518828c2),(75,p 0x10b663165cb52489a294824418820c2),(226,p 0xeb263165ca52479a294824418820c2),(150,p 0xc630318c),(677,p 0x318c)] ?_
  decide +kernel

theorem step85121 : Forces 17 181 15 [1,3,0,11,0,0,9,10,0,12,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step85122 : Forces 17 181 15 [1,3,14,11,0,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step133286 : Forces 17 181 17 [1,3,0,11,14,0,9,10,0,12,6,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step133287 : Forces 17 181 17 [1,3,16,11,14,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step133288 : Forces 17 181 17 [1,3,0,11,14,16,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step133289 : Forces 17 181 17 [1,3,0,11,14,0,9,10,16,12,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(44,p 0x10c28316418a1ac48c620630e5ca31449883c718838c2),(617,p 0x4309cc58d62863124c8314398834518828c2),(88,p 0x42e9ac58c62863124c831439882c518828c2),(176,p 0x42e9ac58c628631244831439882c518828c2),(88,p 0x2174d62c631444831439882c518828c2)] ?_
  decide +kernel

theorem step133290 : Forces 17 181 17 [1,3,0,11,14,0,9,10,0,12,6,16,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e548314418834618830c2),(666,p 0x1ad6894a4318c1c318818c2),(667,p 0x4a52)] ?_
  decide +kernel

theorem step133291 : Forces 17 181 17 [1,3,0,11,14,0,9,10,0,12,6,0,16,8,5,2] [] Required := by
  refine priced 10002 [(588,p 0x85062c6b1464b4a05a4e4c8314418834518828c2),(490,p 0x366316318a2e5250252722398a24418820c2),(197,p 0xc98c59525281e318a24418820c2)] ?_
  decide +kernel

theorem step105393 : Forces 17 181 16 [1,3,0,11,14,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step133286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133287⟩, True.intro⟩, True.intro⟩, step133288⟩, True.intro⟩, True.intro⟩, step133289⟩, True.intro⟩, True.intro⟩, step133290⟩, step133291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85123 : Forces 17 181 15 [1,3,0,11,14,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105393
  decide +kernel

theorem step85124 : Forces 17 181 15 [1,3,0,11,0,14,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine priced 100 [(5,p 0x2185062c731464c4a05a4e292622414834618830c2),(5,p 0x10b66316318a2e525025271e314824418820c2),(1,p 0x859318b18c51725281a294824418820c2),(1,p 0xdb26316252916294824318818c2)] ?_
  decide +kernel

theorem step85125 : Forces 17 181 15 [1,3,0,11,0,0,9,10,14,12,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(122,p 0x2185062c7314318918c40c61cba6414834618830c2),(82,p 0x10c27b16358a18c48c6209a2394834518828c2),(163,p 0x10c27b16358a18c48c6209a239482c518828c2),(82,p 0x861398b1ac50c6249a239482c518828c2),(286,p 0x85d358b18c50c6249a239482c518828c2),(489,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step85126 : Forces 17 181 15 [1,3,0,11,0,0,9,10,0,12,6,14,0,8,5,2] [] Required := by
  refine priced 9999 [(312,p 0x2141ac20d5906a8c98940c49cba641483c718838c2),(313,p 0x2141ac20d58e6a8c98940b49c9a239482c518828c2),(625,p 0x6b5a25291a294a1c318818c2),(625,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step85127 : Forces 17 181 15 [1,3,0,11,0,0,9,10,0,12,6,0,14,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0c58d628b96940b49c9a2394834518828c2),(1,p 0xd98c58c628b94940949c89e294824418820c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step68995 : Forces 17 181 14 [1,3,0,11,0,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85122⟩, True.intro⟩, step85123⟩, step85124⟩, True.intro⟩, True.intro⟩, step85125⟩, True.intro⟩, True.intro⟩, step85126⟩, step85127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49616 : Forces 17 181 13 [1,3,0,11,0,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step68995
  decide +kernel

theorem step49617 : Forces 17 181 13 [1,3,0,11,0,0,9,10,0,0,6,12,0,8,5,2] [] Required := by
  refine priced 10003 [(157,p 0x42835841ab3ac98940c49cba641483c718838c2),(278,p 0x42835841ab36c98940b49c9a2414834618830c2),(302,p 0x42835841ab36c98940b49c9a239482c518828c2),(265,p 0x6b5a5d325281e294a24418820c2)] ?_
  decide +kernel

theorem step49618 : Forces 17 181 13 [1,3,0,11,0,0,9,10,0,0,6,0,12,8,5,2] [] Required := by
  refine priced 10004 [(147,p 0x21418b3ac98940b49caa6414834618830c2),(73,p 0x21418b3ac96940b49c9a2414834618830c2),(146,p 0x21418b36c96940b49c9a2394834618830c2),(220,p 0x21418b36b96940b49c9a2394834518828c2),(37,p 0x1d358b32b94940949c9a239482c518828c2),(476,p 0x1b318b32b94940949c89e294824418820c2),(37,p 0x1b318b2eb94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step27153 : Forces 17 181 12 [1,3,0,11,0,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49612⟩, True.intro⟩, step49613⟩, step49614⟩, True.intro⟩, True.intro⟩, step49615⟩, step49616⟩, True.intro⟩, step49617⟩, step49618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49619 : Forces 17 181 13 [1,3,0,0,11,0,9,10,0,0,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step49620 : Forces 17 181 13 [1,3,12,0,11,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step49621 : Forces 17 181 13 [1,3,0,12,11,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(135,p 0x430a0c59b64c4a05a4e4c931441883c618830c2),(270,p 0x430a0c59b64b4a05a4e4c8314418834518828c2),(271,p 0x4309cc59964b4a05a4e4c8314398834518828c2),(270,p 0x42e9ac5995cb4a0524e44831439882c518828c2),(135,p 0xdb263165c94a4318c1c318818c2),(270,p 0x5294)] ?_
  decide +kernel

theorem step49622 : Forces 17 181 13 [1,3,0,0,11,12,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 10006 [(208,p 0x430a0c5a16cc4a05a4e2d261492913c718838c2),(112,p 0x430a0c59b64c4a05a4e2d261292913c718838c2),(64,p 0x430a0c59b64b4a05a4e2d261292913c718838c2),(112,p 0x430a0c59b64b4a05a4e292612928f34618830c2),(128,p 0x430a0c59b64b4a05a4e252612928f2c518828c2),(159,p 0x859318b2ea92940b1c318818c2),(424,p 0x6cc630a9294891c318818c2)] ?_
  decide +kernel

theorem step49623 : Forces 17 181 13 [1,3,0,0,11,0,9,10,12,0,6,0,0,8,5,2] [] Required := by
  refine priced 9997 [(57,p 0x430a0c59b314918a40b51ca92629134618830c2),(454,p 0x430a0c599314916a40b51c992628f34518828c2),(142,p 0x4309cc599314916a40b51c990628d2c518828c2),(199,p 0x42e9ac5992d4916a40a51c990628d2c518828c2),(426,p 0xeb263165ca52478c628b1c318818c2),(142,p 0x36c98c59729490c630b1c318818c2)] ?_
  decide +kernel

theorem step85128 : Forces 17 181 15 [1,3,0,0,11,0,9,10,0,12,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step85129 : Forces 17 181 15 [1,3,14,0,11,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step85130 : Forces 17 181 15 [1,3,0,14,11,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(354,p 0x2185062c731464c4a05a4e549314418834618830c2),(177,p 0x2185062c6b1464b4a05a4e4c8314418834518828c2),(354,p 0x2174d62c63145cb4a0524e44831431882c518828c2),(265,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step85131 : Forces 17 181 15 [1,3,0,0,11,14,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(127,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(151,p 0x2185062c7b1464c4a05a4e2d261492913c718838c2),(26,p 0x2185062c7b1464c4a05a4e2d261492913c618830c2),(101,p 0x2185062c731464c4a05a4e2d261492913c618830c2),(177,p 0x2185062c731464b4a05a4e292612929134618830c2),(203,p 0x2164c62ca92940b1c318818c2),(481,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step85132 : Forces 17 181 15 [1,3,0,0,11,0,9,10,14,12,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(500,p 0x8613d8b1ac50c624990628f2c518828c2),(333,p 0x85d358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85133 : Forces 17 181 15 [1,3,0,0,11,0,9,10,0,12,6,14,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac20d5906a8d98940c49ca92629134618830c2),(1,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(3,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step85134 : Forces 17 181 15 [1,3,0,0,11,0,9,10,0,12,6,0,14,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0c58d628c96940b49ca90628f34618830c2),(208,p 0x10a0c58d628c96940b49c990628f2c518828c2),(833,p 0x3263165494a078c628b1c318818c2),(209,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step68996 : Forces 17 181 14 [1,3,0,0,11,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85129⟩, step85130⟩, True.intro⟩, step85131⟩, True.intro⟩, True.intro⟩, step85132⟩, True.intro⟩, True.intro⟩, step85133⟩, step85134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49624 : Forces 17 181 13 [1,3,0,0,11,0,9,10,0,12,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step68996
  decide +kernel

theorem step49625 : Forces 17 181 13 [1,3,0,0,11,0,9,10,0,0,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(33,p 0x42835841ab42c98940c49ca9262913c718838c2),(195,p 0x42835841ab3ac98940b49ca92629134618830c2),(195,p 0x42835841ab36c98940b49ca92628f34618830c2),(195,p 0x42835841ab36c98940b49c990628f34618830c2),(97,p 0x42835841ab36c98940b49c990628f2c518828c2),(131,p 0x1ad69725290c630b1c318818c2),(276,p 0x1ad69525290c63091c318818c2),(130,p 0x1525290c63091c318818c2)] ?_
  decide +kernel

theorem step49626 : Forces 17 181 13 [1,3,0,0,11,0,9,10,0,0,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(142,p 0x21418b36c96940b49ca92628f34618830c2),(142,p 0x21418b36c96940b49c992628f34618830c2),(71,p 0x21418b36c96940b49c990628f34618830c2),(71,p 0x21418b36c96940b49c990628f2c518828c2),(212,p 0x21418b36b96940b49c990628f2c518828c2),(426,p 0x1b358b2eb94940949c88e628b24418820c2),(213,p 0x63185c94a478c628b1c318818c2)] ?_
  decide +kernel

theorem step27154 : Forces 17 181 12 [1,3,0,0,11,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49620⟩, step49621⟩, True.intro⟩, step49622⟩, True.intro⟩, True.intro⟩, step49623⟩, step49624⟩, True.intro⟩, step49625⟩, step49626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27155 : Forces 17 181 12 [1,3,0,0,0,11,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(506,p 0x861418b3ac98940b49c5a4c4d13c618830c2),(127,p 0x42e9ac5995c94a04a4e3cd24418820c2),(126,p 0x42d98c5995c94a04a4e3cb24418820c2),(127,p 0x42d98c5975494a04a4e34b24418820c2),(253,p 0x1d64c62cba64a502c91c318818c2),(127,p 0x759318b2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step27156 : Forces 17 181 12 [1,3,0,0,0,0,9,10,11,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(256,p 0x861418b366292314816a3954cf34618830c2),(257,p 0x861398b3262922d4816a39344f2c518828c2),(256,p 0x861398b325a922d4814a39344f2c518828c2),(257,p 0x42d98c5992d4914a4113cb24418820c2),(256,p 0x6d9318b16a50f2c91c318818c2)] ?_
  decide +kernel

theorem step49627 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step49628 : Forces 17 181 13 [1,3,12,0,0,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step85135 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step85136 : Forces 17 181 15 [1,3,14,12,0,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step133292 : Forces 17 181 17 [1,3,0,12,14,0,9,10,0,11,6,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step133293 : Forces 17 181 17 [1,3,16,12,14,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step133294 : Forces 17 181 17 [1,3,0,12,14,16,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b1ec519312816938b4984a4a3c718838c2),(1,p 0x430a0c58d628c96940b49c524c34618830c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step133295 : Forces 17 181 17 [1,3,0,12,14,0,9,10,16,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step133296 : Forces 17 181 17 [1,3,0,12,14,0,9,10,0,11,6,16,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e548314418834618830c2),(666,p 0x1ad6894a4318c1c318818c2),(667,p 0x4a52)] ?_
  decide +kernel

theorem step133297 : Forces 17 181 17 [1,3,0,12,14,0,9,10,0,11,6,0,16,8,5,2] [] Required := by
  refine priced 10002 [(588,p 0x85062c6b1464b4a05a4e4c8314418834518828c2),(490,p 0x366316318a2e5250252722398a24418820c2),(197,p 0xc98c59525281e318a24418820c2)] ?_
  decide +kernel

theorem step105394 : Forces 17 181 16 [1,3,0,12,14,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step133292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133293⟩, True.intro⟩, True.intro⟩, step133294⟩, True.intro⟩, True.intro⟩, step133295⟩, True.intro⟩, True.intro⟩, step133296⟩, step133297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85137 : Forces 17 181 15 [1,3,0,12,14,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105394
  decide +kernel

theorem step85138 : Forces 17 181 15 [1,3,0,12,0,14,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 100 [(5,p 0x2185062c731464c4a05a4e292622414834618830c2),(5,p 0x10b66316318a2e525025271e314824418820c2),(1,p 0x859318b18c51725281a294824418820c2),(1,p 0xdb26316252916294824318818c2)] ?_
  decide +kernel

theorem step85139 : Forces 17 181 15 [1,3,0,12,0,0,9,10,14,11,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(122,p 0x2185062c7314318918c40c61cba6414834618830c2),(82,p 0x10c27b16358a18c48c6209a2394834518828c2),(163,p 0x10c27b16358a18c48c6209a239482c518828c2),(82,p 0x861398b1ac50c6249a239482c518828c2),(286,p 0x85d358b18c50c6249a239482c518828c2),(489,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step85140 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,11,6,14,0,8,5,2] [] Required := by
  refine priced 9999 [(312,p 0x2141ac20d5906a8c98940c49cba641483c718838c2),(313,p 0x2141ac20d58e6a8c98940b49c9a239482c518828c2),(625,p 0x6b5a25291a294a1c318818c2),(625,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step85141 : Forces 17 181 15 [1,3,0,12,0,0,9,10,0,11,6,0,14,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0c58d628b96940b49c9a2394834518828c2),(1,p 0xd98c58c628b94940949c89e294824418820c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step68997 : Forces 17 181 14 [1,3,0,12,0,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85136⟩, True.intro⟩, step85137⟩, step85138⟩, True.intro⟩, True.intro⟩, step85139⟩, True.intro⟩, True.intro⟩, step85140⟩, step85141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49629 : Forces 17 181 13 [1,3,0,12,0,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step68997
  decide +kernel

theorem step85142 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,11,6,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step85143 : Forces 17 181 15 [1,3,14,0,12,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step133298 : Forces 17 181 17 [1,3,0,14,12,0,9,10,0,11,6,0,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step133299 : Forces 17 181 17 [1,3,16,14,12,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step133300 : Forces 17 181 17 [1,3,0,14,12,16,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b1ec519312816938b4984a4a3c718838c2),(1,p 0x430a0c58d628c96940b49c524c34618830c2),(1,p 0x216cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step133301 : Forces 17 181 17 [1,3,0,14,12,0,9,10,16,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step133302 : Forces 17 181 17 [1,3,0,14,12,0,9,10,0,11,6,16,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e548314418834618830c2),(666,p 0x1ad6894a4318c1c318818c2),(667,p 0x4a52)] ?_
  decide +kernel

theorem step133303 : Forces 17 181 17 [1,3,0,14,12,0,9,10,0,11,6,0,16,8,5,2] [] Required := by
  refine priced 10002 [(588,p 0x85062c6b1464b4a05a4e4c8314418834518828c2),(490,p 0x366316318a2e5250252722398a24418820c2),(197,p 0xc98c59525281e318a24418820c2)] ?_
  decide +kernel

theorem step105395 : Forces 17 181 16 [1,3,0,14,12,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step133298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133299⟩, True.intro⟩, True.intro⟩, step133300⟩, True.intro⟩, True.intro⟩, step133301⟩, True.intro⟩, True.intro⟩, step133302⟩, step133303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85144 : Forces 17 181 15 [1,3,0,14,12,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step105395
  decide +kernel

theorem step85145 : Forces 17 181 15 [1,3,0,0,12,14,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(127,p 0x2185062c83146cc4a05a4e2d261492913c718838c2),(151,p 0x2185062c7b1464c4a05a4e2d261492913c718838c2),(26,p 0x2185062c7b1464c4a05a4e2d261492913c618830c2),(101,p 0x2185062c731464c4a05a4e2d261492913c618830c2),(177,p 0x2185062c731464b4a05a4e292612929134618830c2),(203,p 0x2164c62ca92940b1c318818c2),(481,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step85146 : Forces 17 181 15 [1,3,0,0,12,0,9,10,14,11,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(500,p 0x8613d8b1ac50c624990628f2c518828c2),(333,p 0x85d358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step85147 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,11,6,14,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac20d5906a8d98940c49ca92629134618830c2),(1,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(3,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step85148 : Forces 17 181 15 [1,3,0,0,12,0,9,10,0,11,6,0,14,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0x10a0c58d628c96940b49ca90628f34618830c2),(208,p 0x10a0c58d628c96940b49c990628f2c518828c2),(833,p 0x3263165494a078c628b1c318818c2),(209,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step68998 : Forces 17 181 14 [1,3,0,0,12,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step85142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85143⟩, step85144⟩, True.intro⟩, step85145⟩, True.intro⟩, True.intro⟩, step85146⟩, True.intro⟩, True.intro⟩, step85147⟩, step85148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49630 : Forces 17 181 13 [1,3,0,0,12,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step68998
  decide +kernel

theorem step49631 : Forces 17 181 13 [1,3,0,0,0,12,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(167,p 0x430a0c590628c98940b49c5a4c4d13c718838c2),(166,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(167,p 0x430a0c58e628c98940b49c5a4c4d134618830c2),(333,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(167,p 0x74c6304a523491c318818c2),(333,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step49632 : Forces 17 181 13 [1,3,0,0,0,0,9,10,12,11,6,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c4154cf34618830c2),(4,p 0x10c28316358a18c49544f34618830c2),(12,p 0x10c27316358a18c49344f34518828c2),(8,p 0x85b318b18c5113cb24418820c2),(4,p 0x36c98c58f3491c318818c2),(2,p 0xd98c60d2c91c318818c2)] ?_
  decide +kernel

theorem step49633 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,11,6,12,0,8,5,2] [] Required := by
  refine priced 9999 [(55,p 0x42835841ab20d51b31281893954cf34618830c2),(328,p 0x42835841ab1ad51931281693954cf34618830c2),(54,p 0x42835841ab1ad519312816939544f34618830c2),(219,p 0x42835841ab1ad5192d2816939544f34618830c2),(54,p 0x42835841ab1ad5192d2816939544f2c518828c2),(547,p 0x35ad12948d2c91c318818c2),(382,p 0x2108)] ?_
  decide +kernel

theorem step49634 : Forces 17 181 13 [1,3,0,0,0,0,9,10,0,11,6,0,12,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x21418b1cc5192d2816939344f2c518828c2),(555,p 0x1b318b18c51729281293913cb24418820c2),(556,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step27157 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step49627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49628⟩, step49629⟩, step49630⟩, step49631⟩, True.intro⟩, True.intro⟩, step49632⟩, True.intro⟩, True.intro⟩, step49633⟩, step49634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27158 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,0,6,11,0,8,5,2] [] Required := by
  refine priced 10005 [(523,p 0x8506b0835675931281693954d134618830c2),(131,p 0x8506b08356759312816939344f2c518828c2),(130,p 0xd6b4b92948f2c91c318818c2),(719,p 0xd6b4a92948d2c91c318818c2)] ?_
  decide +kernel

theorem step27159 : Forces 17 181 12 [1,3,0,0,0,0,9,10,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 6 8 12 14 19 ?_
  decide +kernel

theorem step10928 : Forces 17 181 11 [1,3,0,0,0,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step27151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27152⟩, step27153⟩, step27154⟩, step27155⟩, True.intro⟩, True.intro⟩, step27156⟩, step27157⟩, True.intro⟩, step27158⟩, step27159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
