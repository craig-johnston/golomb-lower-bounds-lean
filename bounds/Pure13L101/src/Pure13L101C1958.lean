import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46751 : Forces 13 101 9 [3,1,0,0,0,6,0,5,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46752 : Forces 13 101 9 [3,1,8,0,0,6,0,5,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step46753 : Forces 13 101 9 [3,1,0,8,0,6,0,5,7,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314918a41524e622394834618828c2),(1,p 0x659314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step46754 : Forces 13 101 9 [3,1,0,0,8,6,0,5,7,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a41524e612728d34618828c2),(1,p 0x659314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step46755 : Forces 13 101 9 [3,1,0,0,0,6,8,5,7,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step46756 : Forces 13 101 9 [3,1,0,0,0,6,0,5,7,8,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95930 : Forces 13 101 10 [3,1,0,0,0,6,0,5,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95931 : Forces 13 101 10 [3,1,9,0,0,6,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245212 : Forces 13 101 12 [3,1,0,9,0,6,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245213 : Forces 13 101 12 [3,1,11,9,0,6,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step245214 : Forces 13 101 12 [3,1,0,9,11,6,0,5,7,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520a94730939441c834618830c2),(257,p 0xc98a48c520a92730839439c834618828c2),(513,p 0x64c52462904c939841ca2c518820c2)] ?_
  decide +kernel

theorem step245215 : Forces 13 101 12 [3,1,0,9,0,6,11,5,7,0,8,2] [] Required := by
  refine priced 9996 [(79,p 0xc98a48c520628e314626494834618830c2),(238,p 0xc98a48c520528e294626414834618830c2),(1032,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step245216 : Forces 13 101 12 [3,1,0,9,0,6,0,5,7,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e62239482c518828c2),(1,p 0x1324e61e31482c518820c2)] ?_
  decide +kernel

theorem step160609 : Forces 13 101 11 [3,1,0,9,0,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step245212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245213⟩, True.intro⟩, step245214⟩, True.intro⟩, step245215⟩, True.intro⟩, True.intro⟩, step245216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95932 : Forces 13 101 10 [3,1,0,9,0,6,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160609
  decide +kernel

theorem step245217 : Forces 13 101 12 [3,1,0,0,9,6,0,5,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step245218 : Forces 13 101 12 [3,1,11,0,9,6,0,5,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step245219 : Forces 13 101 12 [3,1,0,11,9,6,0,5,7,0,8,2] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520a94730939441c834618830c2),(1,p 0xc98a48c520a92730839439c834618828c2)] ?_
  decide +kernel

theorem step245220 : Forces 13 101 12 [3,1,0,0,9,6,11,5,7,0,8,2] [] Required := by
  refine priced 9998 [(238,p 0x326292314814a38f34618828c2),(714,p 0x326292314814a38f2c518828c2),(477,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step245221 : Forces 13 101 12 [3,1,0,0,9,6,0,5,7,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step160610 : Forces 13 101 11 [3,1,0,0,9,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step245217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245218⟩, step245219⟩, True.intro⟩, True.intro⟩, step245220⟩, True.intro⟩, True.intro⟩, step245221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95933 : Forces 13 101 10 [3,1,0,0,9,6,0,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160610
  decide +kernel

theorem step95934 : Forces 13 101 10 [3,1,0,0,0,6,9,5,7,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95935 : Forces 13 101 10 [3,1,0,0,0,6,0,5,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46757 : Forces 13 101 9 [3,1,0,0,0,6,0,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step95930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95931⟩, step95932⟩, step95933⟩, True.intro⟩, step95934⟩, True.intro⟩, True.intro⟩, step95935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20424 : Forces 13 101 8 [3,1,0,0,0,6,0,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step46751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46752⟩, step46753⟩, step46754⟩, True.intro⟩, step46755⟩, True.intro⟩, True.intro⟩, step46756⟩, step46757⟩, True.intro⟩
  decide +kernel

theorem step46758 : Forces 13 101 9 [3,1,0,0,0,6,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160611 : Forces 13 101 11 [3,1,8,0,0,6,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step160612 : Forces 13 101 11 [3,1,8,10,0,6,0,5,0,7,0,2] [] Required := by
  refine priced 10004 [(541,p 0x3262d464c4a0a94731118a40c51862882942),(270,p 0x64c5a8a94941320e61a2948),(1081,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step245222 : Forces 13 101 12 [3,1,8,0,10,6,0,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step245223 : Forces 13 101 12 [3,1,8,11,10,6,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step245224 : Forces 13 101 12 [3,1,8,0,10,6,11,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245225 : Forces 13 101 12 [3,1,8,0,10,6,0,5,11,7,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step245226 : Forces 13 101 12 [3,1,8,0,10,6,0,5,0,7,11,2] [] Required := by
  refine priced 11 [(2,p 0x2a525044839858841842082102),(1,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step160613 : Forces 13 101 11 [3,1,8,0,10,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step245222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step245223⟩, True.intro⟩, True.intro⟩, step245224⟩, True.intro⟩, step245225⟩, True.intro⟩, step245226⟩, True.intro⟩
  decide +kernel

theorem step160614 : Forces 13 101 11 [3,1,8,0,0,6,10,5,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(1666,p 0x62d625291a2108)] ?_
  decide +kernel

theorem step160615 : Forces 13 101 11 [3,1,8,0,0,6,0,5,10,7,0,2] [] Required := by
  refine priced 10000 [(208,p 0x3262d4316918b41528e62678c41862083102),(417,p 0x3262d4316918b41524e62268c41862082902),(208,p 0x64c5a888e730d24420c2104),(1042,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step160616 : Forces 13 101 11 [3,1,8,0,0,6,0,5,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step95936 : Forces 13 101 10 [3,1,8,0,0,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160612⟩, step160613⟩, True.intro⟩, step160614⟩, True.intro⟩, step160615⟩, True.intro⟩, step160616⟩, True.intro⟩
  decide +kernel

theorem step46759 : Forces 13 101 9 [3,1,8,0,0,6,0,5,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step95936
  decide +kernel

theorem step95937 : Forces 13 101 10 [3,1,0,8,0,6,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step95938 : Forces 13 101 10 [3,1,9,8,0,6,0,5,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step95939 : Forces 13 101 10 [3,1,0,8,9,6,0,5,0,7,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step160617 : Forces 13 101 11 [3,1,0,8,0,6,9,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160618 : Forces 13 101 11 [3,1,10,8,0,6,9,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step160619 : Forces 13 101 11 [3,1,0,8,10,6,9,5,0,7,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160620 : Forces 13 101 11 [3,1,0,8,0,6,9,5,10,7,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step245227 : Forces 13 101 12 [3,1,0,8,0,6,9,5,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step245228 : Forces 13 101 12 [3,1,11,8,0,6,9,5,0,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step245229 : Forces 13 101 12 [3,1,0,8,11,6,9,5,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step245230 : Forces 13 101 12 [3,1,0,8,0,6,9,5,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step160621 : Forces 13 101 11 [3,1,0,8,0,6,9,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step245227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245228⟩, True.intro⟩, step245229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95940 : Forces 13 101 10 [3,1,0,8,0,6,9,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160618⟩, True.intro⟩, step160619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160620⟩, True.intro⟩, step160621⟩, True.intro⟩
  decide +kernel

theorem step95941 : Forces 13 101 10 [3,1,0,8,0,6,0,5,9,7,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step160622 : Forces 13 101 11 [3,1,0,8,0,6,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160623 : Forces 13 101 11 [3,1,10,8,0,6,0,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160624 : Forces 13 101 11 [3,1,0,8,10,6,0,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step160625 : Forces 13 101 11 [3,1,0,8,0,6,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step160626 : Forces 13 101 11 [3,1,0,8,0,6,0,5,10,7,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step95942 : Forces 13 101 10 [3,1,0,8,0,6,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step160622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160623⟩, True.intro⟩, step160624⟩, True.intro⟩, step160625⟩, True.intro⟩, step160626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46760 : Forces 13 101 9 [3,1,0,8,0,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step95937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95938⟩, True.intro⟩, step95939⟩, True.intro⟩, step95940⟩, True.intro⟩, step95941⟩, True.intro⟩, step95942⟩, True.intro⟩
  decide +kernel

theorem step95943 : Forces 13 101 10 [3,1,0,0,8,6,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245231 : Forces 13 101 12 [3,1,9,0,8,6,0,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step245232 : Forces 13 101 12 [3,1,9,11,8,6,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step245233 : Forces 13 101 12 [3,1,9,0,8,6,11,5,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a326250292714930949478c41862083102),(893,p 0x3262d45494a058841842082102),(893,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step245234 : Forces 13 101 12 [3,1,9,0,8,6,0,5,11,7,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step245235 : Forces 13 101 12 [3,1,9,0,8,6,0,5,0,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step160627 : Forces 13 101 11 [3,1,9,0,8,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step245231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step245232⟩, True.intro⟩, True.intro⟩, step245233⟩, True.intro⟩, step245234⟩, True.intro⟩, step245235⟩, True.intro⟩
  decide +kernel

theorem step95944 : Forces 13 101 10 [3,1,9,0,8,6,0,5,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step160627
  decide +kernel

theorem step95945 : Forces 13 101 10 [3,1,0,9,8,6,0,5,0,7,0,2] [] Required := by
  refine priced 9996 [(104,p 0x3262d464c4a0c98730a39449c834618830c2),(729,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step95946 : Forces 13 101 10 [3,1,0,0,8,6,9,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step95947 : Forces 13 101 10 [3,1,0,0,8,6,0,5,9,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step160628 : Forces 13 101 11 [3,1,0,0,8,6,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step160629 : Forces 13 101 11 [3,1,10,0,8,6,0,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160630 : Forces 13 101 11 [3,1,0,10,8,6,0,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step160631 : Forces 13 101 11 [3,1,0,0,8,6,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step160632 : Forces 13 101 11 [3,1,0,0,8,6,0,5,10,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step95948 : Forces 13 101 10 [3,1,0,0,8,6,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step160628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160629⟩, step160630⟩, True.intro⟩, True.intro⟩, step160631⟩, True.intro⟩, step160632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46761 : Forces 13 101 9 [3,1,0,0,8,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step95943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95944⟩, step95945⟩, True.intro⟩, True.intro⟩, step95946⟩, True.intro⟩, step95947⟩, True.intro⟩, step95948⟩, True.intro⟩
  decide +kernel

theorem step95949 : Forces 13 101 10 [3,1,0,0,0,6,8,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95950 : Forces 13 101 10 [3,1,9,0,0,6,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step160633 : Forces 13 101 11 [3,1,0,9,0,6,8,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160634 : Forces 13 101 11 [3,1,10,9,0,6,8,5,0,7,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step160635 : Forces 13 101 11 [3,1,0,9,10,6,8,5,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step160636 : Forces 13 101 11 [3,1,0,9,0,6,8,5,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160637 : Forces 13 101 11 [3,1,0,9,0,6,8,5,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step95951 : Forces 13 101 10 [3,1,0,9,0,6,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160634⟩, True.intro⟩, step160635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160636⟩, True.intro⟩, step160637⟩, True.intro⟩
  decide +kernel

theorem step95952 : Forces 13 101 10 [3,1,0,0,9,6,8,5,0,7,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step95953 : Forces 13 101 10 [3,1,0,0,0,6,8,5,9,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step160638 : Forces 13 101 11 [3,1,0,0,0,6,8,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step160639 : Forces 13 101 11 [3,1,10,0,0,6,8,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step341196 : Forces 13 101 13 [3,1,0,10,0,6,8,5,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341197 : Forces 13 101 13 [3,1,12,10,0,6,8,5,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step341198 : Forces 13 101 13 [3,1,0,10,12,6,8,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step341199 : Forces 13 101 13 [3,1,0,10,0,6,8,5,12,7,9,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step245236 : Forces 13 101 12 [3,1,0,10,0,6,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step341196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341197⟩, True.intro⟩, step341198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160640 : Forces 13 101 11 [3,1,0,10,0,6,8,5,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step245236
  decide +kernel

theorem step160641 : Forces 13 101 11 [3,1,0,0,10,6,8,5,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step160642 : Forces 13 101 11 [3,1,0,0,0,6,8,5,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step95954 : Forces 13 101 10 [3,1,0,0,0,6,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step160638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160639⟩, step160640⟩, step160641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46762 : Forces 13 101 9 [3,1,0,0,0,6,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step95949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95950⟩, step95951⟩, step95952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95953⟩, True.intro⟩, step95954⟩, True.intro⟩
  decide +kernel

theorem step46763 : Forces 13 101 9 [3,1,0,0,0,6,0,5,8,7,0,2] [] Required := by
  refine priced 10000 [(312,p 0x64c5a862d231682a51cc4cd34618830c2),(313,p 0x64c5a862d231682a49cc44d2c518820c2),(625,p 0x64c5a862d231682641cc3cd24418820c2)] ?_
  decide +kernel

theorem step95955 : Forces 13 101 10 [3,1,0,0,0,6,0,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step95956 : Forces 13 101 10 [3,1,9,0,0,6,0,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245237 : Forces 13 101 12 [3,1,0,9,0,6,0,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245238 : Forces 13 101 12 [3,1,11,9,0,6,0,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step245239 : Forces 13 101 12 [3,1,0,9,11,6,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step245240 : Forces 13 101 12 [3,1,0,9,0,6,11,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step245241 : Forces 13 101 12 [3,1,0,9,0,6,0,5,11,7,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step160643 : Forces 13 101 11 [3,1,0,9,0,6,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step245237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245238⟩, True.intro⟩, step245239⟩, True.intro⟩, step245240⟩, True.intro⟩, step245241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95957 : Forces 13 101 10 [3,1,0,9,0,6,0,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160643
  decide +kernel

theorem step95958 : Forces 13 101 10 [3,1,0,0,9,6,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step95959 : Forces 13 101 10 [3,1,0,0,0,6,9,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step95960 : Forces 13 101 10 [3,1,0,0,0,6,0,5,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step46764 : Forces 13 101 9 [3,1,0,0,0,6,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step95955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95956⟩, step95957⟩, step95958⟩, True.intro⟩, step95959⟩, True.intro⟩, step95960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20425 : Forces 13 101 8 [3,1,0,0,0,6,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step46758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46759⟩, step46760⟩, step46761⟩, True.intro⟩, step46762⟩, True.intro⟩, step46763⟩, True.intro⟩, step46764⟩, True.intro⟩
  decide +kernel

end Pure13L101
