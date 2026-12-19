import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1732 : Forces 14 118 7 [1,0,0,0,0,3,0,4,0,0,0,5,2] [6] Required := by
  refine priced 58 [(4,p 0x36db65a5054939889e6962882),(2,p 0x36daa52504c839879a4922082),(2,p 0x36aa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1733 : Forces 14 118 7 [1,6,0,0,0,3,0,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 11 13 7 ?_
  decide +kernel

theorem step9179 : Forces 14 118 9 [1,0,6,0,0,3,0,4,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f1883162882),(2,p 0x1b6d529282641cc3cd1083122082),(2,p 0x6d54c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34614 : Forces 14 118 11 [1,8,6,0,0,3,0,4,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34615 : Forces 14 118 11 [1,8,6,10,0,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34616 : Forces 14 118 11 [1,8,6,0,10,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 9999 [(361,p 0x6db6cd4a0a94730939478c41862083102),(603,p 0x6db5ca4a0990730839468c41842082102),(482,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step34617 : Forces 14 118 11 [1,8,6,0,0,3,10,4,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step34618 : Forces 14 118 11 [1,8,6,0,0,3,0,4,10,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step66038 : Forces 14 118 12 [1,8,6,0,0,3,0,4,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step66039 : Forces 14 118 12 [1,8,6,11,0,3,0,4,0,10,0,5,2] [] Required := by
  refine priced 73 [(3,p 0x366ad46cb4a0a9473111ca40c51862883142),(1,p 0x6cd5a8b94941320e61e3148),(5,p 0x6cd5a8a94941320e61e3148),(1,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step66040 : Forces 14 118 12 [1,8,6,0,11,3,0,4,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step66041 : Forces 14 118 12 [1,8,6,0,0,3,11,4,0,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step66042 : Forces 14 118 12 [1,8,6,0,0,3,0,4,11,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step66043 : Forces 14 118 12 [1,8,6,0,0,3,0,4,0,10,11,5,2] [] Required := by
  refine priced 10004 [(385,p 0xd9a941528e62268c41862083102),(769,p 0xa94941120e61e68841842082102),(769,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step34619 : Forces 14 118 11 [1,8,6,0,0,3,0,4,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step66038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66039⟩, step66040⟩, True.intro⟩, step66041⟩, True.intro⟩, step66042⟩, True.intro⟩, step66043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34620 : Forces 14 118 11 [1,8,6,0,0,3,0,4,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step18389 : Forces 14 118 10 [1,8,6,0,0,3,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step34614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34615⟩, step34616⟩, True.intro⟩, step34617⟩, True.intro⟩, step34618⟩, step34619⟩, step34620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9180 : Forces 14 118 9 [1,8,6,0,0,3,0,4,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step18389
  decide +kernel

theorem step9181 : Forces 14 118 9 [1,0,6,8,0,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 10000 [(342,p 0xdb6d96941524e622394818a3162882),(103,p 0xdb6b94941320e61e314818a3122082),(308,p 0xdb6a94941320e61e314818a3122082),(274,p 0x6db54a4a0990730f18a4122082),(103,p 0x6db54a4a0990730d18a4122082),(206,p 0x6d754a4a0990730d18a4122082),(102,p 0x6d754a4a0890730d18a4122082),(172,p 0x1b55325282239cc18a50e1882)] ?_
  decide +kernel

theorem step9182 : Forces 14 118 9 [1,0,6,0,8,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 10004 [(185,p 0xdb6d9a941528e61272911c831a3082),(371,p 0xdb6d9a941524e612729118831a3082),(370,p 0xdb6a94941120e610728d14830e1882),(185,p 0x1b55325282239cc10840e1882),(185,p 0xdaa4a521ce70e1882)] ?_
  decide +kernel

theorem step9183 : Forces 14 118 9 [1,0,6,0,0,3,8,4,0,0,0,5,2] [] Required := by
  refine priced 10007 [(132,p 0xdb6d9a940d49c6a4c5552483264882),(131,p 0xdb6d96940a49c4a4c44f1883162882),(790,p 0x6db54a4a04a4e3cd1083122082),(526,p 0xdaa992940d10840e1882)] ?_
  decide +kernel

theorem step9184 : Forces 14 118 9 [1,0,6,0,0,3,0,4,8,0,0,5,2] [] Required := by
  refine priced 9998 [(102,p 0xdb66a9235482a51cc4cf1c831a3082),(408,p 0xdb66a9235482a51cc4cd18831a3082),(255,p 0xdb65a9229482649cc3cd1883122082),(26,p 0xdae529229482241cc3491083122082),(280,p 0x6d529492241cc3491083122082),(26,p 0x6d529492241cc34910830e1882),(357,p 0x6ca52888e730d10840e1882)] ?_
  decide +kernel

theorem step9185 : Forces 14 118 9 [1,0,6,0,0,3,0,4,0,8,0,5,2] [] Required := by
  refine priced 5000 [(128,p 0xd9ab51b35282a51cc44f18831a3082),(385,p 0xd9ab51729282649cc44d1883122082),(128,p 0xd9ab51529282241cc34910830e1882)] ?_
  decide +kernel

theorem step9186 : Forces 14 118 9 [1,0,6,0,0,3,0,4,0,0,8,5,2] [] Required := by
  refine priced 10003 [(470,p 0x6db2d282649cc44d1883122082),(303,p 0x6d729282649cc3cd1883122082),(56,p 0x6d529282649cc3cd1883122082),(304,p 0x6d529282241cc3cd1883122082),(27,p 0x6d525282241cc34910830e1882),(111,p 0x5d325282239cc34910830e1882),(552,p 0x154c94a088e730d10840e1882),(111,p 0x55325280e738d10840e1882)] ?_
  decide +kernel

theorem step3825 : Forces 14 118 8 [1,0,6,0,0,3,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9180⟩, True.intro⟩, step9181⟩, step9182⟩, True.intro⟩, step9183⟩, True.intro⟩, step9184⟩, step9185⟩, step9186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1734 : Forces 14 118 7 [1,0,6,0,0,3,0,4,0,0,0,5,2] [] Required := by
  refine advance 11 13 ?_ step3825
  decide +kernel

theorem step1735 : Forces 14 118 7 [1,0,0,6,0,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 10004 [(156,p 0x1b6db35282a51cc4c929069a3082),(157,p 0x1b6db35282649cc44829069a3082),(312,p 0x1b6d729282649cc3c62905922082),(313,p 0x1b6d529282649cc3c62905922082),(312,p 0x1b6d529282641cc3c62904922082),(313,p 0x2d6b0a1082),(312,p 0xa1082)] ?_
  decide +kernel

theorem step1736 : Forces 14 118 7 [1,0,0,0,6,3,0,4,0,0,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1b6db35282a51cc24e52279a3082),(152,p 0x1b6db35282a49cc24e51e69a3082),(151,p 0x1b6db2d282a49cc24e51e69a3082),(303,p 0x1b6d525282241cc1ce51a48e1882),(303,p 0x36a92948f1ce61238e1882),(303,p 0x2ea92948739c38a1082)] ?_
  decide +kernel

theorem step1737 : Forces 14 118 7 [1,0,0,0,0,3,6,4,0,0,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x1b6db292814938a49889e7962882),(363,p 0x1b6db292814938949889e6922082),(182,p 0x1b6d9292812938949889e5922082),(364,p 0x1b6d5252812938949879a4922082),(182,p 0x6d75494a079648e1882),(182,p 0x1b5ca4a479248e1882),(181,p 0x94a438a1082),(637,p 0xa1082)] ?_
  decide +kernel

theorem step1738 : Forces 14 118 7 [1,0,0,0,0,3,0,4,6,0,0,5,2] [] Required := by
  refine priced 10001 [(472,p 0x1b6cd5246a905cb3989a669a3082),(94,p 0x1b6cd5246a9054a39899a6962882),(283,p 0x1b5ca52452904c839869a5922082),(1132,p 0xb5ac38a1082),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step1739 : Forces 14 118 7 [1,0,0,0,0,3,0,4,0,6,0,5,2] [] Required := by
  refine priced 10003 [(203,p 0x1b356a366a5054a398aa269a3082),(135,p 0x1b356a366a5054a39889a69a3082),(135,p 0x1b356a2e5a504c839889a6922082),(135,p 0x1b356a2a52504c839889a4922082),(541,p 0x1b356a2a52504c839879a4922082),(135,p 0x1b356a2a525044839879648e1882),(270,p 0x38a1082),(203,p 0xa1082)] ?_
  decide +kernel

theorem step9187 : Forces 14 118 9 [1,0,0,0,0,3,0,4,0,0,6,5,2] [8] Required := by
  refine priced 58 [(4,p 0xdb65a5054939889e6962882),(2,p 0xdaa52504c839879a4922082),(2,p 0xaa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34621 : Forces 14 118 11 [1,8,0,0,0,3,0,4,0,0,6,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34622 : Forces 14 118 11 [1,8,10,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step112743 : Forces 14 118 13 [1,8,0,10,0,3,0,4,0,0,6,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step112744 : Forces 14 118 13 [1,8,12,10,0,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a92941120e61a3148),(833,p 0x2e992941120e61a3148)] ?_
  decide +kernel

theorem step112745 : Forces 14 118 13 [1,8,0,10,12,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1b6cd4a0992730939441c834618830c2),(333,p 0xdaa4a5044839841ca24318818c2),(167,p 0x5d325282241cc24318818c2)] ?_
  decide +kernel

theorem step112746 : Forces 14 118 13 [1,8,0,10,0,3,12,4,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xdaa525025271e314824418820c2),(1428,p 0x2a992940629418c6)] ?_
  decide +kernel

theorem step112747 : Forces 14 118 13 [1,8,0,10,0,3,0,4,12,0,6,5,2] [] Required := by
  refine priced 10001 [(494,p 0x1b35491aa41528e626414834618830c2),(370,p 0x1b2d4914a41324e61e314824418820c2),(247,p 0x16a51120e61a294824318818c2),(864,p 0x18c6)] ?_
  decide +kernel

theorem step112748 : Forces 14 118 13 [1,8,0,10,0,3,0,4,0,12,6,5,2] [] Required := by
  refine priced 40 [(2,p 0xb94941320e61e314824418820c2),(2,p 0xb94941320e61e314824318818c2),(1,p 0xa94941120e61a314824318818c2),(4,p 0xa9294111ce61a314824318818c2)] ?_
  decide +kernel

theorem step66044 : Forces 14 118 12 [1,8,0,10,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112744⟩, True.intro⟩, step112745⟩, True.intro⟩, step112746⟩, True.intro⟩, step112747⟩, step112748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34623 : Forces 14 118 11 [1,8,0,10,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step66044
  decide +kernel

theorem step34624 : Forces 14 118 11 [1,8,0,0,10,3,0,4,0,0,6,5,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step34625 : Forces 14 118 11 [1,8,0,0,0,3,10,4,0,0,6,5,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step34626 : Forces 14 118 11 [1,8,0,0,0,3,0,4,10,0,6,5,2] [] Required := by
  refine priced 10000 [(735,p 0x366a9235482649cc44d24418820c2),(589,p 0x294a2241cc3491c318818c2),(588,p 0x529444739869218c6),(3235,p 0x59218c6)] ?_
  decide +kernel

theorem step34627 : Forces 14 118 11 [1,8,0,0,0,3,0,4,0,10,6,5,2] [] Required := by
  refine priced 9999 [(789,p 0x1729282241cc3cd24418820c2),(790,p 0x1729282241cc3cd24318818c2),(263,p 0x1729282241cc34d24318818c2),(263,p 0x1525282241cc34d24318818c2)] ?_
  decide +kernel

theorem step18390 : Forces 14 118 10 [1,8,0,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step34621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34622⟩, step34623⟩, step34624⟩, True.intro⟩, step34625⟩, True.intro⟩, step34626⟩, step34627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9188 : Forces 14 118 9 [1,8,0,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step18390
  decide +kernel

theorem step9189 : Forces 14 118 9 [1,0,8,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 10003 [(470,p 0x6db2d282649cc44d1883122082),(303,p 0x6d729282649cc3cd1883122082),(56,p 0x6d529282649cc3cd1883122082),(304,p 0x6d529282241cc3cd1883122082),(27,p 0x6d525282241cc34910830e1882),(111,p 0x5d325282239cc34910830e1882),(552,p 0x154c94a088e730d10840e1882),(111,p 0x55325280e738d10840e1882)] ?_
  decide +kernel

theorem step9190 : Forces 14 118 9 [1,0,0,8,0,3,0,4,0,0,6,5,2] [] Required := by
  refine priced 10000 [(357,p 0x6db35282649cc44829069a3082),(714,p 0x6d729282649cc3c62904922082),(358,p 0x5d325282241cc34629048e1882)] ?_
  decide +kernel

theorem step9191 : Forces 14 118 9 [1,0,0,0,8,3,0,4,0,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step9192 : Forces 14 118 9 [1,0,0,0,0,3,8,4,0,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step9193 : Forces 14 118 9 [1,0,0,0,0,3,0,4,8,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x6cd5246a9054a3989a269a3082),(410,p 0x6cd5246a904c939899e6922082),(82,p 0x52944c839869238e1882),(328,p 0x529444739869238e1882),(82,p 0x529444739869238a1082),(1229,p 0x1238a1082)] ?_
  decide +kernel

theorem step9194 : Forces 14 118 9 [1,0,0,0,0,3,0,4,0,8,6,5,2] [] Required := by
  refine priced 9998 [(182,p 0x366a5054a398aa269a3082),(30,p 0x366a5054a3989a269a3082),(91,p 0x366a504c93989a269a3082),(30,p 0x366a504c939889a69a3082),(182,p 0x2e5a504c939879a6922082),(606,p 0x2a52504c839879a4922082),(303,p 0x264a5044739869238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step3826 : Forces 14 118 8 [1,0,0,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step9187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9188⟩, step9189⟩, step9190⟩, step9191⟩, True.intro⟩, step9192⟩, True.intro⟩, step9193⟩, step9194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1740 : Forces 14 118 7 [1,0,0,0,0,3,0,4,0,0,6,5,2] [] Required := by
  refine advance 11 13 ?_ step3826
  decide +kernel

theorem step847 : Forces 14 118 6 [1,0,0,0,0,3,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step1732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1733⟩, step1734⟩, step1735⟩, step1736⟩, True.intro⟩, step1737⟩, True.intro⟩, step1738⟩, step1739⟩, step1740⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
