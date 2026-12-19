import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25736 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c28316358a3262505d54cf34618830c2),(4,p 0x10c28316358a325a505d544f34618830c2),(12,p 0x10c27316358a325a5055344f34518828c2),(8,p 0x10b66316318a2e52504d13cb24418820c2),(4,p 0x1b64c62c525244f3491c318818c2),(2,p 0x6cc6304a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25737 : Forces 17 181 12 [1,3,11,0,0,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step25738 : Forces 17 181 12 [1,3,0,11,0,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(64,p 0x861418b1ec51931282eaa2414834618830c2),(449,p 0x861418b1cc51931282eaa2414834618830c2),(64,p 0x85d318b18c5172d282a89e31482c518828c2),(64,p 0x85b318b18c51729282689e31482c518828c2),(385,p 0x85b318b18c51729282689a314824418820c2),(128,p 0x36631825292269629481c318818c2)] ?_
  decide +kernel

theorem step47658 : Forces 17 181 13 [1,3,0,0,11,0,0,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step47659 : Forces 17 181 13 [1,3,12,0,11,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47660 : Forces 17 181 13 [1,3,0,12,11,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 84 [(4,p 0x430a0c58e628c989417548314418834618830c2),(1,p 0x42f9ac58c628b96941544831439882c518828c2),(1,p 0x42f9ac58c628b96941544831431882c518828c2),(1,p 0x42e9ac58c628b96941544831431882c518828c2),(1,p 0x42d98c58c628b96941544731431882c518828c2)] ?_
  decide +kernel

theorem step47661 : Forces 17 181 13 [1,3,0,0,11,12,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(156,p 0x430a0c590628c9894172ce61472913c618830c2),(313,p 0x430a0c58f628c98941728e612729134618830c2),(156,p 0x42d98c58c628b96941320e60e728d24418820c2),(312,p 0x42d98c58c628b94941120e60e728d24418820c2),(469,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step83893 : Forces 17 181 15 [1,3,0,0,11,0,12,9,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step83894 : Forces 17 181 15 [1,3,14,0,11,0,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step83895 : Forces 17 181 15 [1,3,0,14,11,0,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(155,p 0x2185062c831464c4a05a4e549314418834618830c2),(155,p 0x2185062c831464c4a05a4e548314418834618830c2),(155,p 0x2185062c731464c4a05a4e548314418834618830c2),(465,p 0x2174c62c63145cb4a0524e44831431882c518828c2),(78,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step83896 : Forces 17 181 15 [1,3,0,0,11,14,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(542,p 0x2185062c831464c4a05a4e2d261492913c718838c2),(54,p 0x85b318b18c517292812938b1c318818c2),(109,p 0x84c630a92940b1c318818c2),(54,p 0x84c630a9294091c318818c2),(108,p 0x1b318c1494891c318818c2),(298,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step83897 : Forces 17 181 15 [1,3,0,0,11,0,12,9,14,6,10,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step83898 : Forces 17 181 15 [1,3,0,0,11,0,12,9,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step83899 : Forces 17 181 15 [1,3,0,0,11,0,12,9,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 9999 [(173,p 0x10a0c590628d98940b49cb94629134618830c2),(606,p 0x109cc58d628b96940a49c890628f2c518828c2),(693,p 0x63185494a078c628b1c318818c2),(130,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step67890 : Forces 17 181 14 [1,3,0,0,11,0,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83894⟩, step83895⟩, True.intro⟩, step83896⟩, True.intro⟩, True.intro⟩, step83897⟩, True.intro⟩, True.intro⟩, step83898⟩, step83899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47662 : Forces 17 181 13 [1,3,0,0,11,0,12,9,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67890
  decide +kernel

theorem step47663 : Forces 17 181 13 [1,3,0,0,11,0,0,9,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(167,p 0x430a0c5906286b1231882ea92629134618830c2),(333,p 0x430a0c58d628631231882ea92628f34618830c2),(167,p 0x10ba6316318a2688e628d2c518828c2),(333,p 0x10b66316318a2688e628b24418820c2),(167,p 0x6cc63078c63091c318818c2)] ?_
  decide +kernel

theorem step47664 : Forces 17 181 13 [1,3,0,0,11,0,0,9,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10002 [(317,p 0x42835841ab20d519312832a92629134618830c2),(318,p 0x42835841ab1cd51931282ea90629134618830c2),(159,p 0x6b5a5494a088c630b1c318818c2),(158,p 0x1ad6894a488c630b1c318818c2),(159,p 0x1ad6894a478c63091c318818c2),(318,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step47665 : Forces 17 181 13 [1,3,0,0,11,0,0,9,0,6,10,0,12,8,5,2] [] Required := by
  refine priced 9999 [(238,p 0x21418b20c51b31282ea92629134618830c2),(476,p 0x21398b1ac5172d282a890628d2c518828c2),(238,p 0x18c61729282278c628b1c318818c2),(715,p 0x631829292278c628b1c318818c2)] ?_
  decide +kernel

theorem step25739 : Forces 17 181 12 [1,3,0,0,11,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47659⟩, step47660⟩, True.intro⟩, step47661⟩, step47662⟩, True.intro⟩, step47663⟩, True.intro⟩, True.intro⟩, step47664⟩, step47665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25740 : Forces 17 181 12 [1,3,0,0,0,11,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(400,p 0x861418b20c51931282e59cc4d134618830c2),(667,p 0x85b318b18c51729282241cc3cd24418820c2),(133,p 0x36c98c59525282239cc3491c318818c2),(133,p 0xd98c6094a439ce3491c318818c2),(134,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step47666 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47667 : Forces 17 181 13 [1,3,12,0,0,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47668 : Forces 17 181 13 [1,3,0,12,0,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(85,p 0x430a0c58f628c98940b49caa2414834618830c2),(428,p 0x430a0c58e628c98940b49caa2414834618830c2),(85,p 0x42e98c58c628b96940a49c89e31482c518828c2),(257,p 0x42d98c58c628b94940949c89e31482c418820c2),(171,p 0x42d98c58c628b94940949c89a294824418820c2),(85,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step83900 : Forces 17 181 15 [1,3,0,0,12,0,11,9,0,6,10,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step83901 : Forces 17 181 15 [1,3,14,0,12,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step83902 : Forces 17 181 15 [1,3,0,14,12,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0x2185062c731464c4a05a4e548314418834618830c2),(1,p 0x2174d62c63145cb4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step83903 : Forces 17 181 15 [1,3,0,0,12,14,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(542,p 0x2185062c831464c4a05a4e2d261492913c718838c2),(54,p 0x85b318b18c517292812938b1c318818c2),(109,p 0x84c630a92940b1c318818c2),(54,p 0x84c630a9294091c318818c2),(108,p 0x1b318c1494891c318818c2),(298,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step83904 : Forces 17 181 15 [1,3,0,0,12,0,11,9,14,6,10,0,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step83905 : Forces 17 181 15 [1,3,0,0,12,0,11,9,0,6,10,14,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step83906 : Forces 17 181 15 [1,3,0,0,12,0,11,9,0,6,10,0,14,8,5,2] [] Required := by
  refine priced 9999 [(173,p 0x10a0c590628d98940b49cb94629134618830c2),(606,p 0x109cc58d628b96940a49c890628f2c518828c2),(693,p 0x63185494a078c628b1c318818c2),(130,p 0x631825290c63091c318818c2)] ?_
  decide +kernel

theorem step67891 : Forces 17 181 14 [1,3,0,0,12,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83901⟩, step83902⟩, True.intro⟩, step83903⟩, True.intro⟩, True.intro⟩, step83904⟩, True.intro⟩, True.intro⟩, step83905⟩, step83906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47669 : Forces 17 181 13 [1,3,0,0,12,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67891
  decide +kernel

theorem step47670 : Forces 17 181 13 [1,3,0,0,0,12,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10005 [(132,p 0x430a0c590628d98940b49c5a4c5513c718838c2),(166,p 0x430a0c590628c98940b49c5a4c4d13c718838c2),(33,p 0x430a0c590628c98940b49c5a4c4d13c618830c2),(99,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(33,p 0x430a0c590628c96940b49c524c45134618830c2),(430,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(314,p 0x6cc6304a522c91c318818c2),(132,p 0x2108)] ?_
  decide +kernel

theorem step47671 : Forces 17 181 13 [1,3,0,0,0,0,11,9,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b14318918c4154cf34618830c2),(4,p 0x10c28316358a18c49544f34618830c2),(12,p 0x10c27316358a18c49344f34518828c2),(8,p 0x85b318b18c5113cb24418820c2),(4,p 0x36c98c58f3491c318818c2),(2,p 0xd98c60d2c91c318818c2)] ?_
  decide +kernel

theorem step47672 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x42835841ab20d51b31281893974d134618830c2),(1282,p 0x35ad12948d2c91c318818c2),(513,p 0x63182108)] ?_
  decide +kernel

theorem step47673 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,6,10,0,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step25741 : Forces 17 181 12 [1,3,0,0,0,0,11,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47667⟩, step47668⟩, step47669⟩, step47670⟩, True.intro⟩, True.intro⟩, step47671⟩, True.intro⟩, True.intro⟩, step47672⟩, step47673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25742 : Forces 17 181 12 [1,3,0,0,0,0,0,9,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(181,p 0x861418b1cc50c62463105d54d134618830c2),(124,p 0x861418b1ac50c62463105d54cf34618830c2),(181,p 0x861418b1ac50c62463105d544f34618830c2),(22,p 0x2184d62c631455344d34518828c2),(195,p 0x2184d62c631455344d2c518828c2),(22,p 0x2174d62c631455144d2c518828c2),(123,p 0x216cc62c63144d13cb24418820c2),(124,p 0x216cc62c631445134b24418820c2),(7,p 0xeb2631645134924318818c2),(80,p 0x36631844d2c91c318818c2),(65,p 0x6cc63089a294a1c318818c2),(51,p 0x18c6)] ?_
  decide +kernel

theorem step25743 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,6,10,11,0,8,5,2] [] Required := by
  refine priced 10003 [(333,p 0x8506b0835641aa3262506554d134618830c2),(334,p 0x8506b0835635aa3262505d544f34618830c2),(333,p 0xd6b44a5244d2c91c318818c2),(333,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25744 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 9999 [(357,p 0x428316418a325a505d545134618830c2),(357,p 0x3a6b16318a2e5a504d13cd2c418820c2),(357,p 0x366316318a2e52504d13cb24418820c2),(119,p 0x366316318a2e525044f34b1c318818c2),(239,p 0xc630525244f34b1c318818c2)] ?_
  decide +kernel

theorem step10420 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25737⟩, step25738⟩, step25739⟩, step25740⟩, step25741⟩, True.intro⟩, step25742⟩, True.intro⟩, True.intro⟩, step25743⟩, step25744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25745 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25746 : Forces 17 181 12 [1,3,11,0,0,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step47674 : Forces 17 181 13 [1,3,0,11,0,0,0,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47675 : Forces 17 181 13 [1,3,12,11,0,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47676 : Forces 17 181 13 [1,3,0,11,12,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(405,p 0x42835884e5a8c989417548314418834618830c2),(271,p 0x4283586cc5a8c9694154c8314398834518828c2),(135,p 0x4283586cc5a8c96941544731431882c518828c2),(135,p 0x426b5864c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step83907 : Forces 17 181 15 [1,3,0,11,0,12,0,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step83908 : Forces 17 181 15 [1,3,14,11,0,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x213dac3262d45ca4a0890730f18a40a51852882942),(476,p 0x426b5864c5a8a94941120e61a3148),(1429,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step83909 : Forces 17 181 15 [1,3,0,11,14,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131611 : Forces 17 181 17 [1,3,0,11,0,12,14,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131612 : Forces 17 181 17 [1,3,16,11,0,12,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x7cd6b0c98b51529281e3148),(1,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step131613 : Forces 17 181 17 [1,3,0,11,16,12,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c98940a49c524c34618830c2),(454,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step131614 : Forces 17 181 17 [1,3,0,11,0,12,14,9,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x8506b0e9ab50c5a462d02d6722394834518828c2),(2,p 0x4283586cc5a862d231682239482c518828c2),(1,p 0x2139ac3262d42d691e314824418820c2),(1,p 0x2135ac3262d42d691a314824418820c2)] ?_
  decide +kernel

theorem step131615 : Forces 17 181 17 [1,3,0,11,0,12,14,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step131616 : Forces 17 181 17 [1,3,0,11,0,12,14,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step104346 : Forces 17 181 16 [1,3,0,11,0,12,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131612⟩, True.intro⟩, step131613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131614⟩, True.intro⟩, step131615⟩, True.intro⟩, step131616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83910 : Forces 17 181 15 [1,3,0,11,0,12,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104346
  decide +kernel

theorem step83911 : Forces 17 181 15 [1,3,0,11,0,12,0,9,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(288,p 0x2141ac4272d4316918b41728e626414834618830c2),(225,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(192,p 0x109cd619316a16b49520e61e314824418820c2),(96,p 0x109cd619316a16b49320e61a314824418820c2),(257,p 0x109ad619316a16b49320e61a314824418820c2),(96,p 0x109ad619316a16b49120e61a314824418820c2)] ?_
  decide +kernel

theorem step83912 : Forces 17 181 15 [1,3,0,11,0,12,0,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step83913 : Forces 17 181 15 [1,3,0,11,0,12,0,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67892 : Forces 17 181 14 [1,3,0,11,0,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83908⟩, True.intro⟩, step83909⟩, True.intro⟩, step83910⟩, True.intro⟩, step83911⟩, True.intro⟩, step83912⟩, True.intro⟩, step83913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47677 : Forces 17 181 13 [1,3,0,11,0,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67892
  decide +kernel

theorem step83914 : Forces 17 181 15 [1,3,0,11,0,0,12,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83915 : Forces 17 181 15 [1,3,14,11,0,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step83916 : Forces 17 181 15 [1,3,0,11,14,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131617 : Forces 17 181 17 [1,3,0,11,0,14,12,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131618 : Forces 17 181 17 [1,3,16,11,0,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0c98b51529281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step131619 : Forces 17 181 17 [1,3,0,11,16,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(296,p 0x42835884e5a8c98940b49c524c34618830c2),(532,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(119,p 0x2141ac3662d45ca4a0524e2c518828c2),(591,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step131620 : Forces 17 181 17 [1,3,0,11,0,14,12,9,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x8506b0e9ab50c5a462d02d6722394834518828c2),(2,p 0x4283586cc5a862d231682239482c518828c2),(1,p 0x2139ac3262d42d691e314824418820c2),(1,p 0x2135ac3262d42d691a314824418820c2)] ?_
  decide +kernel

theorem step131621 : Forces 17 181 17 [1,3,0,11,0,14,12,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step131622 : Forces 17 181 17 [1,3,0,11,0,14,12,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step104347 : Forces 17 181 16 [1,3,0,11,0,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131618⟩, True.intro⟩, step131619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131620⟩, True.intro⟩, step131621⟩, True.intro⟩, step131622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83917 : Forces 17 181 15 [1,3,0,11,0,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104347
  decide +kernel

theorem step83918 : Forces 17 181 15 [1,3,0,11,0,0,12,9,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83919 : Forces 17 181 15 [1,3,0,11,0,0,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step83920 : Forces 17 181 15 [1,3,0,11,0,0,12,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67893 : Forces 17 181 14 [1,3,0,11,0,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83915⟩, True.intro⟩, step83916⟩, step83917⟩, True.intro⟩, True.intro⟩, step83918⟩, True.intro⟩, step83919⟩, True.intro⟩, step83920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47678 : Forces 17 181 13 [1,3,0,11,0,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67893
  decide +kernel

theorem step47679 : Forces 17 181 13 [1,3,0,11,0,0,0,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(103,p 0x42835874d5a862d231682aaa2394834618830c2),(309,p 0x42835874d5a862d231682aaa2394834518828c2),(103,p 0x4283586cc5a862d231682aaa2394834518828c2),(413,p 0x4283586cc5a862d231682a99e31482c518828c2),(103,p 0x42835864c5a862d231682a99e31482c518828c2)] ?_
  decide +kernel

theorem step47680 : Forces 17 181 13 [1,3,0,11,0,0,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10000 [(565,p 0x42835841ab1cd51931282eaa2414834618830c2),(113,p 0x109cd6192d282a89e31482c518828c2),(226,p 0x109ad61729282689e294824418820c2),(282,p 0x1ad6894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step47681 : Forces 17 181 13 [1,3,0,11,0,0,0,9,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step25747 : Forces 17 181 12 [1,3,0,11,0,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47675⟩, True.intro⟩, step47676⟩, step47677⟩, step47678⟩, True.intro⟩, step47679⟩, True.intro⟩, step47680⟩, True.intro⟩, step47681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47682 : Forces 17 181 13 [1,3,0,0,11,0,0,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step47683 : Forces 17 181 13 [1,3,12,0,11,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47684 : Forces 17 181 13 [1,3,0,12,11,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(405,p 0x42835884e5a8c989417548314418834618830c2),(271,p 0x4283586cc5a8c9694154c8314398834518828c2),(135,p 0x4283586cc5a8c96941544731431882c518828c2),(135,p 0x426b5864c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step83921 : Forces 17 181 15 [1,3,0,0,11,12,0,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step131623 : Forces 17 181 17 [1,3,14,0,11,12,0,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step131624 : Forces 17 181 17 [1,3,14,16,11,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step176980 : Forces 17 181 20 [1,3,14,0,11,12,16,9,0,6,0,10,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176981 : Forces 17 181 20 [1,3,14,19,11,12,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step176982 : Forces 17 181 20 [1,3,14,0,11,12,16,9,19,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step176983 : Forces 17 181 20 [1,3,14,0,11,12,16,9,0,6,19,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step176984 : Forces 17 181 20 [1,3,14,0,11,12,16,9,0,6,0,10,19,8,5,2] [] Required := by
  refine collision 5 8 11 14 37 ?_
  decide +kernel

theorem step172514 : Forces 17 181 19 [1,3,14,0,11,12,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step176980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176982⟩, True.intro⟩, step176983⟩, True.intro⟩, step176984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157323 : Forces 17 181 18 [1,3,14,0,11,12,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 0 3 ?_ step172514
  decide +kernel

theorem step131625 : Forces 17 181 17 [1,3,14,0,11,12,16,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 1 3 ?_ step157323
  decide +kernel

theorem step131626 : Forces 17 181 17 [1,3,14,0,11,12,0,9,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step131627 : Forces 17 181 17 [1,3,14,0,11,12,0,9,0,6,16,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step131628 : Forces 17 181 17 [1,3,14,0,11,12,0,9,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad464b4a0a92730839468c41852082902),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step104348 : Forces 17 181 16 [1,3,14,0,11,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131624⟩, True.intro⟩, True.intro⟩, step131625⟩, True.intro⟩, step131626⟩, True.intro⟩, step131627⟩, True.intro⟩, step131628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83922 : Forces 17 181 15 [1,3,14,0,11,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104348
  decide +kernel

theorem step83923 : Forces 17 181 15 [1,3,0,14,11,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step83924 : Forces 17 181 15 [1,3,0,0,11,12,14,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step83925 : Forces 17 181 15 [1,3,0,0,11,12,0,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step83926 : Forces 17 181 15 [1,3,0,0,11,12,0,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10003 [(74,p 0x2141ac20d5906a8c98941728e61472913c718838c2),(355,p 0x2141ac20d5906a8c98941728e612729134618830c2),(24,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(197,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(24,p 0x2141ac1cd58d6a8c98941524e610728f34618830c2),(564,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step83927 : Forces 17 181 15 [1,3,0,0,11,12,0,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step67894 : Forces 17 181 14 [1,3,0,0,11,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83922⟩, step83923⟩, True.intro⟩, True.intro⟩, step83924⟩, True.intro⟩, step83925⟩, True.intro⟩, step83926⟩, True.intro⟩, step83927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47685 : Forces 17 181 13 [1,3,0,0,11,12,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67894
  decide +kernel

theorem step83928 : Forces 17 181 15 [1,3,0,0,11,0,12,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step83929 : Forces 17 181 15 [1,3,14,0,11,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step83930 : Forces 17 181 15 [1,3,0,14,11,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131629 : Forces 17 181 17 [1,3,0,0,11,14,12,9,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157324 : Forces 17 181 18 [1,3,16,0,11,14,12,9,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157325 : Forces 17 181 18 [1,3,16,17,11,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step157326 : Forces 17 181 18 [1,3,16,0,11,14,12,9,17,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step172515 : Forces 17 181 19 [1,3,16,0,11,14,12,9,0,6,17,10,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172516 : Forces 17 181 19 [1,3,16,18,11,14,12,9,0,6,17,10,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 37 ?_
  decide +kernel

theorem step172517 : Forces 17 181 19 [1,3,16,0,11,14,12,9,18,6,17,10,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step172518 : Forces 17 181 19 [1,3,16,0,11,14,12,9,0,6,17,10,18,8,5,2] [] Required := by
  refine collision 9 12 12 16 33 ?_
  decide +kernel

theorem step157327 : Forces 17 181 18 [1,3,16,0,11,14,12,9,0,6,17,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157328 : Forces 17 181 18 [1,3,16,0,11,14,12,9,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step131630 : Forces 17 181 17 [1,3,16,0,11,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157326⟩, True.intro⟩, step157327⟩, True.intro⟩, step157328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131631 : Forces 17 181 17 [1,3,0,16,11,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(296,p 0x42835884e5a8c98940b49c524c34618830c2),(532,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(119,p 0x2141ac3662d45ca4a0524e2c518828c2),(591,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step131632 : Forces 17 181 17 [1,3,0,0,11,14,12,9,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step131633 : Forces 17 181 17 [1,3,0,0,11,14,12,9,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step131634 : Forces 17 181 17 [1,3,0,0,11,14,12,9,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step104349 : Forces 17 181 16 [1,3,0,0,11,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131630⟩, step131631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131632⟩, True.intro⟩, step131633⟩, True.intro⟩, step131634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83931 : Forces 17 181 15 [1,3,0,0,11,14,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104349
  decide +kernel

theorem step83932 : Forces 17 181 15 [1,3,0,0,11,0,12,9,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x2141ac4282d4356918b40c59ca94629134618830c2),(400,p 0x10a0d61b316a18b48b5a0a90628f2c518828c2),(444,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(14,p 0x84e6b0c98b50b5a488e628b24318818c2),(311,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step83933 : Forces 17 181 15 [1,3,0,0,11,0,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step83934 : Forces 17 181 15 [1,3,0,0,11,0,12,9,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step67895 : Forces 17 181 14 [1,3,0,0,11,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83929⟩, step83930⟩, True.intro⟩, step83931⟩, True.intro⟩, True.intro⟩, step83932⟩, True.intro⟩, step83933⟩, True.intro⟩, step83934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47686 : Forces 17 181 13 [1,3,0,0,11,0,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67895
  decide +kernel

theorem step47687 : Forces 17 181 13 [1,3,0,0,11,0,0,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x42835884e5a862d231682ea94629134618830c2),(1,p 0x4283586cc5a862d22d682aa90628d2c518828c2),(1,p 0x4283586cc5a862d22d682a88e628d2c518828c2),(1,p 0x1ad6972d6a1e68c62891c318818c2)] ?_
  decide +kernel

theorem step47688 : Forces 17 181 13 [1,3,0,0,11,0,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10002 [(317,p 0x42835841ab20d519312832a92629134618830c2),(318,p 0x42835841ab1cd51931282ea90629134618830c2),(159,p 0x6b5a5494a088c630b1c318818c2),(158,p 0x1ad6894a488c630b1c318818c2),(159,p 0x1ad6894a478c63091c318818c2),(318,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step47689 : Forces 17 181 13 [1,3,0,0,11,0,0,9,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step25748 : Forces 17 181 12 [1,3,0,0,11,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47683⟩, step47684⟩, True.intro⟩, step47685⟩, step47686⟩, True.intro⟩, step47687⟩, True.intro⟩, step47688⟩, True.intro⟩, step47689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
