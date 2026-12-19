import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90546 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,10,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step90547 : Forces 17 181 15 [1,3,14,0,0,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step114078 : Forces 17 181 16 [1,3,0,14,0,0,9,0,12,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step114079 : Forces 17 181 16 [1,3,15,14,0,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144707 : Forces 17 181 17 [1,3,0,14,15,0,9,0,12,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144708 : Forces 17 181 17 [1,3,16,14,15,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step167374 : Forces 17 181 18 [1,3,0,14,15,16,9,0,12,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167375 : Forces 17 181 18 [1,3,17,14,15,16,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 31 ?_
  decide +kernel

theorem step167376 : Forces 17 181 18 [1,3,0,14,15,16,9,17,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step167377 : Forces 17 181 18 [1,3,0,14,15,16,9,0,12,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167378 : Forces 17 181 18 [1,3,0,14,15,16,9,0,12,10,8,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step144709 : Forces 17 181 17 [1,3,0,14,15,16,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167377⟩, step167378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144710 : Forces 17 181 17 [1,3,0,14,15,0,9,16,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step144711 : Forces 17 181 17 [1,3,0,14,15,0,9,0,12,10,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x8506b0835635aa2e5a0e4c8314398834518828c2),(435,p 0x42835839ab2e520e44731439882c518828c2),(1739,p 0x10840631818c6)] ?_
  decide +kernel

theorem step144712 : Forces 17 181 17 [1,3,0,14,15,0,9,0,12,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114080 : Forces 17 181 16 [1,3,0,14,15,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144708⟩, True.intro⟩, True.intro⟩, step144709⟩, True.intro⟩, step144710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144711⟩, step144712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144713 : Forces 17 181 17 [1,3,0,14,0,15,9,0,12,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144714 : Forces 17 181 17 [1,3,16,14,0,15,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step144715 : Forces 17 181 17 [1,3,0,14,16,15,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step144716 : Forces 17 181 17 [1,3,0,14,0,15,9,16,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(371,p 0x10b66316318a1e314824418820c2),(370,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step144717 : Forces 17 181 17 [1,3,0,14,0,15,9,0,12,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144718 : Forces 17 181 17 [1,3,0,14,0,15,9,0,12,10,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step114081 : Forces 17 181 16 [1,3,0,14,0,15,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144714⟩, True.intro⟩, step144715⟩, True.intro⟩, True.intro⟩, step144716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144717⟩, step144718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114082 : Forces 17 181 16 [1,3,0,14,0,0,9,15,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x10c28316398a18c48c620aa239482c518828c2),(641,p 0x42d98c58c62889e294824418820c2),(513,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114083 : Forces 17 181 16 [1,3,0,14,0,0,9,0,12,10,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0d6106ac6b545cb41c9a239482c518828c2),(1026,p 0x21081a294a1c318818c2),(513,p 0x21081a294a)] ?_
  decide +kernel

theorem step114084 : Forces 17 181 16 [1,3,0,14,0,0,9,0,12,10,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c58d62863125ca41c99e39482c518828c2),(953,p 0x6cc62c631454941c89e294824418820c2),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step90548 : Forces 17 181 15 [1,3,0,14,0,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114079⟩, True.intro⟩, step114080⟩, step114081⟩, True.intro⟩, step114082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114083⟩, step114084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114085 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step114086 : Forces 17 181 16 [1,3,15,0,14,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144719 : Forces 17 181 17 [1,3,0,15,14,0,9,0,12,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144720 : Forces 17 181 17 [1,3,16,15,14,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071e318a),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step144721 : Forces 17 181 17 [1,3,0,15,14,16,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 30 ?_
  decide +kernel

theorem step144722 : Forces 17 181 17 [1,3,0,15,14,0,9,16,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step144723 : Forces 17 181 17 [1,3,0,15,14,0,9,0,12,10,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x8506b0835635aa2e5a0e4c8314398834518828c2),(435,p 0x42835839ab2e520e44731439882c518828c2),(1739,p 0x10840631818c6)] ?_
  decide +kernel

theorem step144724 : Forces 17 181 17 [1,3,0,15,14,0,9,0,12,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114087 : Forces 17 181 16 [1,3,0,15,14,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144720⟩, True.intro⟩, True.intro⟩, step144721⟩, True.intro⟩, step144722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144723⟩, step144724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114088 : Forces 17 181 16 [1,3,0,0,14,15,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2185062c83143d8932620e2d061482913c718838c2),(351,p 0x2164c62c990838b1c318818c2),(702,p 0x1d64c62c990838b1c318818c2),(526,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step114089 : Forces 17 181 16 [1,3,0,0,14,0,9,15,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step114090 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,10,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(318,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(159,p 0x6b5a21080c63091c318818c2),(635,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step114091 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,10,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e62863125cb41c990628f2c518828c2),(1250,p 0x3263164c841c78c628b1c318818c2),(833,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90549 : Forces 17 181 15 [1,3,0,0,14,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114086⟩, step114087⟩, True.intro⟩, step114088⟩, True.intro⟩, step114089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114090⟩, step114091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90550 : Forces 17 181 15 [1,3,0,0,0,14,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 5002 [(115,p 0x430a0c590628731264c41c5a0c5513c718838c2),(115,p 0x430a0c58d62863125cb41c4a0c44f2c518828c2),(230,p 0x216cc62c631454941c420c3cb24418820c2),(287,p 0x6cc63042102c91c318818c2),(460,p 0x162108)] ?_
  decide +kernel

theorem step90551 : Forces 17 181 15 [1,3,0,0,0,0,9,14,12,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90552 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,10,8,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step90553 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,10,8,0,14,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x6cc62c990838f34b1c318818c2)] ?_
  decide +kernel

theorem step71697 : Forces 17 181 14 [1,3,0,0,0,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90547⟩, step90548⟩, step90549⟩, step90550⟩, True.intro⟩, step90551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90552⟩, step90553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53645 : Forces 17 181 13 [1,3,0,0,0,0,9,0,12,10,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71697
  decide +kernel

theorem step53646 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,10,8,12,0,6,5,2] [] Required := by
  refine priced 10002 [(235,p 0x8506b083563daa32c96839544f34618830c2),(236,p 0x8506b0835635aa32b96839544f34618830c2),(235,p 0x8506b0835635aa32b96839344f2c518828c2),(353,p 0xd6b4990840d2c91c318818c2),(1176,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53647 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,10,8,0,12,6,5,2] [] Required := by
  refine collision 9 11 12 14 18 ?_
  decide +kernel

theorem step12031 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,8,10,0,6,5,2] [] Required := by
  refine priced 9998 [(138,p 0x10a0d6106ad0b2c9883954d13c718838c2),(83,p 0x10a0d6106aceb2c9883954d13c618830c2),(552,p 0x10a0d6106accb2b94839344f2c518828c2),(37,p 0xbaa890838f2cb1c318818c2),(240,p 0xbaa890838f2c91c318818c2),(37,p 0xba6890838f2c91c318818c2),(276,p 0x2a990840f2c91c318818c2),(37,p 0x2a990840d2c91c318818c2),(221,p 0x5494a42108)] ?_
  decide +kernel

theorem step12032 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,8,0,10,6,5,2] [] Required := by
  refine priced 10002 [(291,p 0x85062cdb2b96839544f34618830c2),(389,p 0x84e62cdb2b94839344f34518828c2),(194,p 0x74d62cbaea9283913cb24418820c2),(97,p 0x6cd62cbae99283913cb24418820c2),(97,p 0x6cc62cbaa992838f34b1c318818c2),(97,p 0xd630baa992838f34b1c318818c2),(97,p 0xc630baa890838f3491c318818c2)] ?_
  decide +kernel

theorem step12033 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,8,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb262505d54cf34618830c2),(4,p 0x2185062cdb25a505d544f34618830c2),(12,p 0x2184e62cdb25a5055344f34518828c2),(8,p 0x216cc62ccae52504d13cb24418820c2),(4,p 0x6d9318b2e525244f3491c318818c2),(2,p 0x1b318c2a4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step12034 : Forces 17 181 11 [1,3,10,0,0,0,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step53648 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931282eaa6394834618830c2),(4,p 0x10c283166d92d282eaa2394834618830c2),(12,p 0x10c273166d92d282a9a2394834518828c2),(8,p 0x10b6631665729282689e294824418820c2),(4,p 0xdb263165ca4a489e314a1c318818c2),(2,p 0x3663185494a479a294a1c318818c2)] ?_
  decide +kernel

theorem step53649 : Forces 17 181 13 [1,3,12,10,0,0,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x861418b3ad98941755320a41051872883942),(114,p 0x861418b36d9894175531ca40e51872883942),(18,p 0x861418b36c9894175531ca40e51872883942),(246,p 0x861398b36c96941555118a40c51862883142),(13,p 0x861398b36c9694154d118a40c51852882942),(42,p 0x85d358b32b96941344f18a40a51852882942),(464,p 0x2174d62ccae52504d13c52902946),(41,p 0x216cd62ccae52504d13c52902946),(5,p 0x1d6cc62ccaa4a5044f3452902946),(36,p 0x1b6cc62ccaa4a5044f3452902946),(5,p 0x1b6cc62cbaa4a5044f3452902946),(39,p 0x1b64c62cbaa4a5044f3452902946),(4,p 0x36c98c5975494a089e314a),(41,p 0x36c98c5975494a089e294a),(91,p 0xdb263165c94a489a294a),(5,p 0xdb263165494a489a294a),(986,p 0x3663185494a479a294a),(135,p 0x18c61525291e318c)] ?_
  decide +kernel

theorem step53650 : Forces 17 181 13 [1,3,0,10,12,0,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10005 [(521,p 0x861418b36c9894174c8314418834618830c2),(208,p 0x861398b32b9694154c831439882c518828c2),(209,p 0x85b318b32b96941344731431882c518828c2),(104,p 0x1ad69525291e318c),(312,p 0xa52839ce)] ?_
  decide +kernel

theorem step53651 : Forces 17 181 13 [1,3,0,10,0,12,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(625,p 0x861418b36c98941728e622414834618830c2),(208,p 0x85b318b32b94941320e61a294824418820c2),(209,p 0x859318b2ea92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step90554 : Forces 17 181 15 [1,3,0,10,0,0,12,9,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49caa6394834618830c2),(4,p 0x861418b36c96940b49caa2394834618830c2),(12,p 0x861398b36c96940a49c9a2394834518828c2),(8,p 0x85b318b32b94940949c89e294824418820c2),(4,p 0x36c98c59729291e314a1c318818c2),(2,p 0xd98c61525291a294a1c318818c2)] ?_
  decide +kernel

theorem step90555 : Forces 17 181 15 [1,3,14,10,0,0,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61525291a294a)] ?_
  decide +kernel

theorem step90556 : Forces 17 181 15 [1,3,0,10,14,0,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 82 [(4,p 0x430a0c59b64c4a05a4e4c8314418834618830c2),(2,p 0x4309cc5995cb4a0524e4c831439882c518828c2),(1,p 0x42d98c5995ca4a04a4e44731431882c518828c2),(1,p 0x42d98c5995ca4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step114092 : Forces 17 181 16 [1,3,0,10,0,14,12,9,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step114093 : Forces 17 181 16 [1,3,15,10,0,14,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a4294a)] ?_
  decide +kernel

theorem step114094 : Forces 17 181 16 [1,3,0,10,15,14,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(227,p 0x10c283166d9312816938a4984a4a34618830c2),(455,p 0x861418b36c96940b49c524c34618830c2),(227,p 0x42d98c5995ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step144725 : Forces 17 181 17 [1,3,0,10,0,14,12,9,15,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144726 : Forces 17 181 17 [1,3,16,10,0,14,12,9,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step144727 : Forces 17 181 17 [1,3,0,10,16,14,12,9,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step144728 : Forces 17 181 17 [1,3,0,10,0,14,12,9,15,16,8,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step144729 : Forces 17 181 17 [1,3,0,10,0,14,12,9,15,0,8,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step144730 : Forces 17 181 17 [1,3,0,10,0,14,12,9,15,0,8,0,16,6,5,2] [] Required := by
  refine priced 10000 [(208,p 0x85062cd98a48b5205a8e294622394834618830c2),(417,p 0x4283166cc5245a9029472239482c518828c2),(625,p 0xd98c59729491e314824418820c2)] ?_
  decide +kernel

theorem step114095 : Forces 17 181 16 [1,3,0,10,0,14,12,9,15,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144726⟩, True.intro⟩, step144727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144728⟩, True.intro⟩, step144729⟩, step144730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144731 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144732 : Forces 17 181 17 [1,3,16,10,0,14,12,9,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step144733 : Forces 17 181 17 [1,3,0,10,16,14,12,9,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step144734 : Forces 17 181 17 [1,3,0,10,0,14,12,9,16,15,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x430a0c58d6286312318822414834618830c2),(555,p 0x10b66316318a1a314824418820c2)] ?_
  decide +kernel

theorem step167379 : Forces 17 181 18 [1,3,0,10,0,14,12,9,0,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step167380 : Forces 17 181 18 [1,3,17,10,0,14,12,9,0,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167381 : Forces 17 181 18 [1,3,0,10,17,14,12,9,0,15,8,16,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d58d6a8c98940b49c4a4c34618830c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step167382 : Forces 17 181 18 [1,3,0,10,0,14,12,9,17,15,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step167383 : Forces 17 181 18 [1,3,0,10,0,14,12,9,0,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step144735 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167380⟩, True.intro⟩, step167381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144736 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,15,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114096 : Forces 17 181 16 [1,3,0,10,0,14,12,9,0,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144732⟩, True.intro⟩, step144733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144734⟩, True.intro⟩, True.intro⟩, step144735⟩, step144736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144737 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b64c4a05a4e292626394834618830c2),(4,p 0x2141ac20d59b64b4a05a4e292622394834618830c2),(12,p 0x2141ac1cd59b64b4a0524e252622394834518828c2),(8,p 0x84d6b0cae525025271e294824418820c2),(4,p 0x6b5a5ca4a4314a1c318818c2),(2,p 0x6b5a5494a4294a1c318818c2)] ?_
  decide +kernel

theorem step144738 : Forces 17 181 17 [1,3,16,10,0,14,12,9,0,0,8,15,0,6,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step144739 : Forces 17 181 17 [1,3,0,10,16,14,12,9,0,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step167384 : Forces 17 181 18 [1,3,0,10,0,14,12,9,16,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step167385 : Forces 17 181 18 [1,3,17,10,0,14,12,9,16,0,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167386 : Forces 17 181 18 [1,3,0,10,17,14,12,9,16,0,8,15,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2),(1,p 0x2141ac20d599314916a40b51c528c34618830c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step167387 : Forces 17 181 18 [1,3,0,10,0,14,12,9,16,17,8,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step167388 : Forces 17 181 18 [1,3,0,10,0,14,12,9,16,0,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step144740 : Forces 17 181 17 [1,3,0,10,0,14,12,9,16,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167385⟩, True.intro⟩, step167386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167387⟩, True.intro⟩, True.intro⟩, step167388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167389 : Forces 17 181 18 [1,3,0,10,0,14,12,9,0,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step167390 : Forces 17 181 18 [1,3,17,10,0,14,12,9,0,16,8,15,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167391 : Forces 17 181 18 [1,3,0,10,17,14,12,9,0,16,8,15,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d58d6a8c98940b49c4a4c34618830c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step167392 : Forces 17 181 18 [1,3,0,10,0,14,12,9,17,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step167393 : Forces 17 181 18 [1,3,0,10,0,14,12,9,0,16,8,15,17,6,5,2] [] Required := by
  refine collision 10 12 12 14 23 ?_
  decide +kernel

theorem step144741 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167390⟩, True.intro⟩, step167391⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144742 : Forces 17 181 17 [1,3,0,10,0,14,12,9,0,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b64c4a05a4e292626394834618830c2),(4,p 0x1b64b4a05a4e292622394834618830c2),(12,p 0x1b64b4a0524e252622394834518828c2),(8,p 0xcae525025271e294824418820c2),(4,p 0x5ca4a4314a1c318818c2),(2,p 0x5494a4294a1c318818c2)] ?_
  decide +kernel

theorem step114097 : Forces 17 181 16 [1,3,0,10,0,14,12,9,0,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144738⟩, True.intro⟩, step144739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144740⟩, step144741⟩, True.intro⟩, True.intro⟩, step144742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114098 : Forces 17 181 16 [1,3,0,10,0,14,12,9,0,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90557 : Forces 17 181 15 [1,3,0,10,0,14,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114093⟩, True.intro⟩, step114094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114095⟩, step114096⟩, True.intro⟩, step114097⟩, step114098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90558 : Forces 17 181 15 [1,3,0,10,0,0,12,9,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(805,p 0x4309cc599314916a40a51c9a239482c518828c2),(287,p 0x216cc62cc96a48a52089e314824418820c2),(57,p 0x216cc62cc96a48a52089a294824418820c2),(115,p 0xeb263165ca52479a294824418820c2),(345,p 0x18c60a528318c)] ?_
  decide +kernel

theorem step114099 : Forces 17 181 16 [1,3,0,10,0,0,12,9,0,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114100 : Forces 17 181 16 [1,3,15,10,0,0,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291a294a)] ?_
  decide +kernel

theorem step144743 : Forces 17 181 17 [1,3,0,10,15,0,12,9,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144744 : Forces 17 181 17 [1,3,16,10,15,0,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167394 : Forces 17 181 18 [1,3,0,10,15,16,12,9,0,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167395 : Forces 17 181 18 [1,3,17,10,15,16,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167396 : Forces 17 181 18 [1,3,0,10,15,16,12,9,17,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 31 ?_
  decide +kernel

theorem step167397 : Forces 17 181 18 [1,3,0,10,15,16,12,9,0,14,8,17,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step167398 : Forces 17 181 18 [1,3,0,10,15,16,12,9,0,14,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step144745 : Forces 17 181 17 [1,3,0,10,15,16,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167396⟩, True.intro⟩, True.intro⟩, step167397⟩, step167398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144746 : Forces 17 181 17 [1,3,0,10,15,0,12,9,16,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step144747 : Forces 17 181 17 [1,3,0,10,15,0,12,9,0,14,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d6106ac6b5464c4a05a4e4c8314418834618830c2),(370,p 0x6b5a4c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step144748 : Forces 17 181 17 [1,3,0,10,15,0,12,9,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step114101 : Forces 17 181 16 [1,3,0,10,15,0,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144744⟩, True.intro⟩, True.intro⟩, step144745⟩, True.intro⟩, True.intro⟩, step144746⟩, True.intro⟩, True.intro⟩, step144747⟩, step144748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144749 : Forces 17 181 17 [1,3,0,10,0,15,12,9,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144750 : Forces 17 181 17 [1,3,16,10,0,15,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step167399 : Forces 17 181 18 [1,3,0,10,16,15,12,9,0,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167400 : Forces 17 181 18 [1,3,17,10,16,15,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167401 : Forces 17 181 18 [1,3,0,10,16,15,12,9,17,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 31 ?_
  decide +kernel

theorem step167402 : Forces 17 181 18 [1,3,0,10,16,15,12,9,0,14,8,17,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d58d6a8c98940b49c4a4c34618830c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step167403 : Forces 17 181 18 [1,3,0,10,16,15,12,9,0,14,8,0,17,6,5,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0c58d628c96940b49c524c34618830c2),(333,p 0x6cc62c63145ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step144751 : Forces 17 181 17 [1,3,0,10,16,15,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167401⟩, True.intro⟩, True.intro⟩, step167402⟩, step167403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144752 : Forces 17 181 17 [1,3,0,10,0,15,12,9,16,14,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x430a0c58d6286312318822414834618830c2),(555,p 0x10b66316318a1a314824418820c2)] ?_
  decide +kernel

theorem step167404 : Forces 17 181 18 [1,3,0,10,0,15,12,9,0,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step167405 : Forces 17 181 18 [1,3,17,10,0,15,12,9,0,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167406 : Forces 17 181 18 [1,3,0,10,17,15,12,9,0,14,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step167407 : Forces 17 181 18 [1,3,0,10,0,15,12,9,17,14,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step167408 : Forces 17 181 18 [1,3,0,10,0,15,12,9,0,14,8,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step144753 : Forces 17 181 17 [1,3,0,10,0,15,12,9,0,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167405⟩, True.intro⟩, step167406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144754 : Forces 17 181 17 [1,3,0,10,0,15,12,9,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step114102 : Forces 17 181 16 [1,3,0,10,0,15,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144750⟩, True.intro⟩, step144751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144752⟩, True.intro⟩, True.intro⟩, step144753⟩, step144754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114103 : Forces 17 181 16 [1,3,0,10,0,0,12,9,15,14,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c6249a239482c518828c2),(417,p 0x42c98c58c62889a294824418820c2),(417,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114104 : Forces 17 181 16 [1,3,0,10,0,0,12,9,0,14,8,15,0,6,5,2] [] Required := by
  refine priced 10002 [(312,p 0x2141ac20d58e6a8c98940b49caa2414834618830c2),(313,p 0x2141ac20d58d6a8c98940b49c9a2414834618830c2),(313,p 0x84d6b0b94940949c89a294824418820c2),(156,p 0x25291a294a1c318818c2),(156,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114105 : Forces 17 181 16 [1,3,0,10,0,0,12,9,0,14,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step90559 : Forces 17 181 15 [1,3,0,10,0,0,12,9,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114100⟩, True.intro⟩, step114101⟩, step114102⟩, True.intro⟩, True.intro⟩, step114103⟩, True.intro⟩, True.intro⟩, step114104⟩, step114105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90560 : Forces 17 181 15 [1,3,0,10,0,0,12,9,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 49 [(3,p 0x42835841ab36c98940b49c9a2414834618830c2),(2,p 0x2135ac32b94940949c89a294824418820c2),(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step90561 : Forces 17 181 15 [1,3,0,10,0,0,12,9,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 9998 [(833,p 0x21418b32b96940a49c9a2394834518828c2),(278,p 0x1b318b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step71698 : Forces 17 181 14 [1,3,0,10,0,0,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90555⟩, True.intro⟩, step90556⟩, step90557⟩, True.intro⟩, True.intro⟩, step90558⟩, step90559⟩, True.intro⟩, step90560⟩, step90561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53652 : Forces 17 181 13 [1,3,0,10,0,0,12,9,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71698
  decide +kernel

theorem step53653 : Forces 17 181 13 [1,3,0,10,0,0,0,9,12,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(123,p 0x861418b36629231482eaa6414834618830c2),(165,p 0x861418b36629231482e9a2394834618830c2),(412,p 0x861398b3262922d482a9a239482c518828c2),(411,p 0x85b318b325a9229482689a314824418820c2),(41,p 0x3ac98c59729492679a294824418820c2),(124,p 0x318c14a50f34529418c6)] ?_
  decide +kernel

theorem step53654 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,12,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x861418b1ac51931282e9a2414834618830c2),(555,p 0x85b318b18c51729282689a314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step53655 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,0,8,12,0,6,5,2] [] Required := by
  refine priced 10006 [(455,p 0x8506b083566d931282e9a2414834618830c2),(303,p 0x8506b083566d931282e9a2394834518828c2),(151,p 0x6b5a5494a489a294a1c318818c2),(152,p 0x5494a479a294a1c318818c2),(606,p 0x2a4a523c631818c6),(151,p 0x1e318c)] ?_
  decide +kernel

theorem step53656 : Forces 17 181 13 [1,3,0,10,0,0,0,9,0,0,8,0,12,6,5,2] [] Required := by
  refine priced 10001 [(154,p 0x4283166d92d282a9a2394834618830c2),(461,p 0x4283166572d282a9a239482c518828c2),(462,p 0x3a6b165d729282689a314824418820c2),(308,p 0x3263165d525282279a294824318818c2),(615,p 0x5494a479a294a)] ?_
  decide +kernel

theorem step28840 : Forces 17 181 12 [1,3,0,10,0,0,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53649⟩, True.intro⟩, step53650⟩, step53651⟩, step53652⟩, True.intro⟩, step53653⟩, step53654⟩, True.intro⟩, step53655⟩, step53656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12035 : Forces 17 181 11 [1,3,0,10,0,0,0,9,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28840
  decide +kernel

end Pure17L181
