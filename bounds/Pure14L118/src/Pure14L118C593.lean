import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9035 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34274 : Forces 14 118 11 [1,4,8,0,0,3,0,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step34275 : Forces 14 118 11 [1,4,8,10,0,3,0,6,0,0,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34276 : Forces 14 118 11 [1,4,8,0,10,3,0,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step34277 : Forces 14 118 11 [1,4,8,0,0,3,10,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step65435 : Forces 14 118 12 [1,4,8,0,0,3,0,6,10,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step65436 : Forces 14 118 12 [1,4,8,11,0,3,0,6,10,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step65437 : Forces 14 118 12 [1,4,8,0,11,3,0,6,10,0,0,7,2] [] Required := by
  refine priced 10004 [(244,p 0x36d9aa48d520a94730939488c41862083102),(244,p 0x36d9aa48b520a92730939488c41862083102),(244,p 0x36d9aa48b520a92730939478c41862083102),(1219,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step65438 : Forces 14 118 12 [1,4,8,0,0,3,11,6,10,0,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6529229481e68841842082102),(476,p 0x1b294a1a2108),(952,p 0x294a1a2108)] ?_
  decide +kernel

theorem step65439 : Forces 14 118 12 [1,4,8,0,0,3,0,6,10,11,0,7,2] [] Required := by
  refine priced 10001 [(606,p 0x366ad435691ab41528e62678c41862083102),(455,p 0xd96b51120e61a48841842082102),(303,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step65440 : Forces 14 118 12 [1,4,8,0,0,3,0,6,10,0,11,7,2] [] Required := by
  refine priced 10000 [(263,p 0x1b2d4914a41120e61a68841842082102),(1316,p 0xb94a49120e61a48841842082102),(526,p 0xb94a48f1ce61a2108),(2632,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step34278 : Forces 14 118 11 [1,4,8,0,0,3,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step65435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65436⟩, step65437⟩, True.intro⟩, step65438⟩, True.intro⟩, True.intro⟩, step65439⟩, step65440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65441 : Forces 14 118 12 [1,4,8,0,0,3,0,6,0,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step65442 : Forces 14 118 12 [1,4,8,11,0,3,0,6,0,10,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0x366ad464b4a0a9473111ca40c51862883142),(425,p 0x6cd5a8b94941320e61e3148),(426,p 0x6cd5a8a94941120e61a3148),(851,p 0x64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step65443 : Forces 14 118 12 [1,4,8,0,11,3,0,6,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad45ca4a0992730839468c41852082902),(2,p 0x16b5894a439ce),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step65444 : Forces 14 118 12 [1,4,8,0,0,3,11,6,0,10,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a2a525025271e68841842082102),(476,p 0x1ab59325281a2108),(952,p 0x1325281a2108)] ?_
  decide +kernel

theorem step65445 : Forces 14 118 12 [1,4,8,0,0,3,0,6,11,10,0,7,2] [] Required := by
  refine priced 10001 [(606,p 0x366ad435691ab41528e62678c41862083102),(455,p 0xd96b51120e61a48841842082102),(303,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step65446 : Forces 14 118 12 [1,4,8,0,0,3,0,6,0,10,11,7,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61a68841842082102),(1428,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step34279 : Forces 14 118 11 [1,4,8,0,0,3,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step65441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65442⟩, step65443⟩, True.intro⟩, step65444⟩, True.intro⟩, step65445⟩, True.intro⟩, step65446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34280 : Forces 14 118 11 [1,4,8,0,0,3,0,6,0,0,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x36a94941120e61a68841842082102),(1,p 0xba64a504473986922106),(1,p 0x2a992940f1ce61a2108),(1,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step18228 : Forces 14 118 10 [1,4,8,0,0,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step34274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34275⟩, step34276⟩, True.intro⟩, step34277⟩, True.intro⟩, step34278⟩, step34279⟩, step34280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9036 : Forces 14 118 9 [1,4,8,0,0,3,0,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18228
  decide +kernel

theorem step34281 : Forces 14 118 11 [1,4,0,8,0,3,0,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step34282 : Forces 14 118 11 [1,4,10,8,0,3,0,6,0,0,0,7,2] [] Required := by
  refine priced 10002 [(455,p 0x1b6d729282641cc3c62902946),(454,p 0xdb6a94941120e61a3148),(1364,p 0xdaaa92941120e61a3148)] ?_
  decide +kernel

theorem step34283 : Forces 14 118 11 [1,4,0,8,10,3,0,6,0,0,0,7,2] [] Required := by
  refine priced 23 [(1,p 0x6db6cb4a0a92730939441c83c618830c2),(1,p 0x6db6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step34284 : Forces 14 118 11 [1,4,0,8,0,3,10,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(58,p 0x6db6cb4a0524e29262649483c718838c2),(527,p 0x6db5ca4a04a4e252622394824418820c2),(117,p 0x6db54a4a04a4e252622394824418820c2),(760,p 0x36daa525025271e314824418820c2),(117,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step34285 : Forces 14 118 11 [1,4,0,8,0,3,0,6,10,0,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa41528e626414834618830c2),(416,p 0x6db2d4914a41324e61e314824418820c2),(417,p 0x36b94a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step34286 : Forces 14 118 11 [1,4,0,8,0,3,0,6,0,10,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step65447 : Forces 14 118 12 [1,4,0,8,0,3,0,6,0,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65448 : Forces 14 118 12 [1,4,11,8,0,3,0,6,0,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step65449 : Forces 14 118 12 [1,4,0,8,11,3,0,6,0,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step65450 : Forces 14 118 12 [1,4,0,8,0,3,11,6,0,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step65451 : Forces 14 118 12 [1,4,0,8,0,3,0,6,11,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step65452 : Forces 14 118 12 [1,4,0,8,0,3,0,6,0,11,10,7,2] [] Required := by
  refine priced 9996 [(333,p 0xd9a941528e626414834618830c2),(667,p 0xa94941320e61e314824418820c2),(333,p 0xa94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34287 : Forces 14 118 11 [1,4,0,8,0,3,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step65447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65448⟩, True.intro⟩, step65449⟩, True.intro⟩, step65450⟩, True.intro⟩, step65451⟩, step65452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18229 : Forces 14 118 10 [1,4,0,8,0,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step34281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34282⟩, True.intro⟩, step34283⟩, True.intro⟩, step34284⟩, True.intro⟩, step34285⟩, step34286⟩, step34287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9037 : Forces 14 118 9 [1,4,0,8,0,3,0,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18229
  decide +kernel

theorem step34288 : Forces 14 118 11 [1,4,0,0,8,3,0,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step34289 : Forces 14 118 11 [1,4,10,0,8,3,0,6,0,0,0,7,2] [] Required := by
  refine priced 10004 [(164,p 0x6db6cb4a0a94730939488c41862083102),(492,p 0x6db6cb4a0992730839478c41862083102),(164,p 0x6db54a4a0890730839468a41842082102),(164,p 0x36aa64a504473982108),(1967,p 0x175494a439ce)] ?_
  decide +kernel

theorem step34290 : Forces 14 118 11 [1,4,0,10,8,3,0,6,0,0,0,7,2] [] Required := by
  refine priced 23 [(1,p 0x6db6cb4a0a92730939441c83c618830c2),(1,p 0x6db6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step34291 : Forces 14 118 11 [1,4,0,0,8,3,10,6,0,0,0,7,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step34292 : Forces 14 118 11 [1,4,0,0,8,3,0,6,10,0,0,7,2] [] Required := by
  refine priced 10002 [(118,p 0x6db35491aa41728e614729134618830c2),(411,p 0x6db35491aa41524e612729134618830c2),(118,p 0x6db35491aa41524e612728f34618830c2),(59,p 0x6db35491aa41524e612728d34518828c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34293 : Forces 14 118 11 [1,4,0,0,8,3,0,6,0,10,0,7,2] [] Required := by
  refine priced 10001 [(566,p 0x6cd5a8d9a941528e612729134618830c2),(189,p 0x6cd5a8a94941320e610728d2c418820c2),(63,p 0x6cd5a8a92941120e610728d24418820c2),(188,p 0x6cb5a8992941120e60e728b1c318818c2),(944,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step112299 : Forces 14 118 13 [1,4,0,0,8,3,0,6,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step112300 : Forces 14 118 13 [1,4,12,0,8,3,0,6,0,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112301 : Forces 14 118 13 [1,4,0,12,8,3,0,6,0,0,10,7,2] [] Required := by
  refine priced 10004 [(233,p 0x1b6cd4a0b96730a39449c83c618830c2),(581,p 0x1b64b4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step112302 : Forces 14 118 13 [1,4,0,0,8,3,12,6,0,0,10,7,2] [] Required := by
  refine priced 10000 [(215,p 0x1b6cd4a05a4e2d2614929334618830c2),(968,p 0x6d5292812938d24418820c2),(537,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step112303 : Forces 14 118 13 [1,4,0,0,8,3,0,6,12,0,10,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0xa52878e73091c318818c2)] ?_
  decide +kernel

theorem step150075 : Forces 14 118 14 [1,4,0,0,8,3,0,6,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step150076 : Forces 14 118 14 [1,4,13,0,8,3,0,6,0,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150077 : Forces 14 118 14 [1,4,0,13,8,3,0,6,0,12,10,7,2] [] Required := by
  refine priced 10001 [(463,p 0x6cd4a0a92730939441c834618830c2),(185,p 0x6cb4a0992730839439c834618830c2),(556,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step150078 : Forces 14 118 14 [1,4,0,0,8,3,13,6,0,12,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step150079 : Forces 14 118 14 [1,4,0,0,8,3,0,6,13,12,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step112304 : Forces 14 118 13 [1,4,0,0,8,3,0,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step150075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150076⟩, step150077⟩, True.intro⟩, True.intro⟩, step150078⟩, True.intro⟩, step150079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65453 : Forces 14 118 12 [1,4,0,0,8,3,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step112299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112300⟩, step112301⟩, True.intro⟩, True.intro⟩, step112302⟩, True.intro⟩, step112303⟩, step112304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34294 : Forces 14 118 11 [1,4,0,0,8,3,0,6,0,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step65453
  decide +kernel

theorem step18230 : Forces 14 118 10 [1,4,0,0,8,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step34288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34289⟩, step34290⟩, True.intro⟩, True.intro⟩, step34291⟩, True.intro⟩, step34292⟩, step34293⟩, step34294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9038 : Forces 14 118 9 [1,4,0,0,8,3,0,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18230
  decide +kernel

theorem step9039 : Forces 14 118 9 [1,4,0,0,0,3,8,6,0,0,0,7,2] [] Required := by
  refine priced 4998 [(104,p 0xdb6d9a940d49c6a4c55544818840c2),(417,p 0x6db54a4a04a4e3cd24418820c2),(208,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step34295 : Forces 14 118 11 [1,4,0,0,0,3,0,6,8,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34296 : Forces 14 118 11 [1,4,10,0,0,3,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step34297 : Forces 14 118 11 [1,4,0,10,0,3,0,6,8,0,0,7,2] [] Required := by
  refine priced 42 [(2,p 0x6db35491aa41528e626414834618830c2),(1,p 0x6db2d4914a41324e61a314824418820c2),(1,p 0x6d7294914a41320e61a314824418820c2),(1,p 0x36b94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step34298 : Forces 14 118 11 [1,4,0,0,10,3,0,6,8,0,0,7,2] [] Required := by
  refine priced 10002 [(118,p 0x6db35491aa41728e614729134618830c2),(411,p 0x6db35491aa41524e612729134618830c2),(118,p 0x6db35491aa41524e612728f34618830c2),(59,p 0x6db35491aa41524e612728d34518828c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34299 : Forces 14 118 11 [1,4,0,0,0,3,10,6,8,0,0,7,2] [] Required := by
  refine priced 10003 [(65,p 0x6db35491aa40a51c528c4d13c618830c2),(97,p 0x6db35491aa40a51c528c4d134618830c2),(97,p 0x6db35491aa40a51c528c4cf34618830c2),(65,p 0x6db354916a40a51c528c4cf34618830c2),(97,p 0x1b6cd524529044f34618830c2),(420,p 0x1b6cb52452903cd24418820c2),(195,p 0x1b6ca52452903cd24418820c2),(64,p 0xdb652923cd24418818c2),(292,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34300 : Forces 14 118 11 [1,4,0,0,0,3,0,6,8,10,0,7,2] [] Required := by
  refine priced 10001 [(435,p 0x6cd5a86ad235682e51cc4d134618830c2),(217,p 0x6cd5a86ad235682a51cc44d34618830c2),(109,p 0x6cd5a86ad22d682649cc3cd24418820c2),(163,p 0x1b2d6a2649cc34924418820c2)] ?_
  decide +kernel

theorem step65454 : Forces 14 118 12 [1,4,0,0,0,3,0,6,8,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step112305 : Forces 14 118 13 [1,4,11,0,0,3,0,6,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e62278c41852082902),(2,p 0x1b294914a41320e61e68841842082102),(2,p 0x14a5111ce61a2108)] ?_
  decide +kernel

theorem step150080 : Forces 14 118 14 [1,4,11,12,0,3,0,6,8,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step150081 : Forces 14 118 14 [1,4,11,12,13,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step150082 : Forces 14 118 14 [1,4,11,12,0,3,13,6,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step150083 : Forces 14 118 14 [1,4,11,12,0,3,0,6,8,13,10,7,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step112306 : Forces 14 118 13 [1,4,11,12,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step150080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150081⟩, True.intro⟩, step150082⟩, True.intro⟩, True.intro⟩, step150083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112307 : Forces 14 118 13 [1,4,11,0,12,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step112308 : Forces 14 118 13 [1,4,11,0,0,3,12,6,8,0,10,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step112309 : Forces 14 118 13 [1,4,11,0,0,3,0,6,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step65455 : Forces 14 118 12 [1,4,11,0,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step112305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112306⟩, step112307⟩, True.intro⟩, step112308⟩, True.intro⟩, True.intro⟩, step112309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112310 : Forces 14 118 13 [1,4,0,11,0,3,0,6,8,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112311 : Forces 14 118 13 [1,4,12,11,0,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112312 : Forces 14 118 13 [1,4,0,11,12,3,0,6,8,0,10,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step112313 : Forces 14 118 13 [1,4,0,11,0,3,12,6,8,0,10,7,2] [] Required := by
  refine priced 9996 [(317,p 0xd9aa48d5205a8e294626494834618830c2),(794,p 0x36529229481e314824418820c2),(476,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step112314 : Forces 14 118 13 [1,4,0,11,0,3,0,6,8,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65456 : Forces 14 118 12 [1,4,0,11,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step112310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112311⟩, True.intro⟩, step112312⟩, True.intro⟩, step112313⟩, True.intro⟩, True.intro⟩, step112314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65457 : Forces 14 118 12 [1,4,0,0,11,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step65458 : Forces 14 118 12 [1,4,0,0,0,3,11,6,8,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step65459 : Forces 14 118 12 [1,4,0,0,0,3,0,6,8,11,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step34301 : Forces 14 118 11 [1,4,0,0,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step65454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65455⟩, step65456⟩, step65457⟩, True.intro⟩, step65458⟩, True.intro⟩, True.intro⟩, step65459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18231 : Forces 14 118 10 [1,4,0,0,0,3,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step34295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34296⟩, step34297⟩, step34298⟩, True.intro⟩, step34299⟩, True.intro⟩, True.intro⟩, step34300⟩, step34301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9040 : Forces 14 118 9 [1,4,0,0,0,3,0,6,8,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18231
  decide +kernel

theorem step34302 : Forces 14 118 11 [1,4,0,0,0,3,0,6,0,8,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step65460 : Forces 14 118 12 [1,4,10,0,0,3,0,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step65461 : Forces 14 118 12 [1,4,10,11,0,3,0,6,0,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step65462 : Forces 14 118 12 [1,4,10,0,11,3,0,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65463 : Forces 14 118 12 [1,4,10,0,0,3,11,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step65464 : Forces 14 118 12 [1,4,10,0,0,3,0,6,11,8,0,7,2] [] Required := by
  refine priced 10001 [(606,p 0x366ad435691ab41528e62678c41862083102),(455,p 0xd96b51120e61a48841842082102),(303,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step65465 : Forces 14 118 12 [1,4,10,0,0,3,0,6,0,8,11,7,2] [] Required := by
  refine priced 10002 [(1429,p 0xb94941120e61e68841842082102),(714,p 0x2a52504483986922106)] ?_
  decide +kernel

theorem step34303 : Forces 14 118 11 [1,4,10,0,0,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step65460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65461⟩, step65462⟩, True.intro⟩, step65463⟩, True.intro⟩, step65464⟩, True.intro⟩, step65465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34304 : Forces 14 118 11 [1,4,0,10,0,3,0,6,0,8,0,7,2] [] Required := by
  refine priced 10005 [(364,p 0x6cd5a8d9a941528e626414834618830c2),(181,p 0x6cd5a8b94941320e61e314824418820c2),(546,p 0x6cd5a8a94941320e61e314824418820c2),(182,p 0x6cd5a8a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step65466 : Forces 14 118 12 [1,4,0,0,10,3,0,6,0,8,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step112315 : Forces 14 118 13 [1,4,11,0,10,3,0,6,0,8,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112316 : Forces 14 118 13 [1,4,11,12,10,3,0,6,0,8,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step112317 : Forces 14 118 13 [1,4,11,0,10,3,12,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step112318 : Forces 14 118 13 [1,4,11,0,10,3,0,6,12,8,0,7,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step167957 : Forces 14 118 15 [1,4,11,0,10,3,0,6,0,8,12,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step167958 : Forces 14 118 15 [1,4,11,14,10,3,0,6,0,8,12,7,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step167959 : Forces 14 118 15 [1,4,11,0,10,3,14,6,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step167960 : Forces 14 118 15 [1,4,11,0,10,3,0,6,14,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step150084 : Forces 14 118 14 [1,4,11,0,10,3,0,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step167957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167958⟩, True.intro⟩, True.intro⟩, step167959⟩, True.intro⟩, step167960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112319 : Forces 14 118 13 [1,4,11,0,10,3,0,6,0,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step150084
  decide +kernel

theorem step65467 : Forces 14 118 12 [1,4,11,0,10,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step112315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112316⟩, True.intro⟩, True.intro⟩, step112317⟩, True.intro⟩, step112318⟩, True.intro⟩, step112319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65468 : Forces 14 118 12 [1,4,0,11,10,3,0,6,0,8,0,7,2] [] Required := by
  refine priced 42 [(2,p 0x366ad46cd4a0a94730939441c834618830c2),(3,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step65469 : Forces 14 118 12 [1,4,0,0,10,3,11,6,0,8,0,7,2] [] Required := by
  refine priced 9998 [(86,p 0x366ad46cd4a05a4e29261492913c618830c2),(345,p 0x366ad46cb4a0524e25261292913c618830c2),(86,p 0x366ad46cb4a0524e252612929134618830c2),(86,p 0x6cc5a8a92940d1c318818c2),(1035,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step65470 : Forces 14 118 12 [1,4,0,0,10,3,0,6,11,8,0,7,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step65471 : Forces 14 118 12 [1,4,0,0,10,3,0,6,0,8,11,7,2] [] Required := by
  refine priced 10002 [(286,p 0xd9a941528e612728f34618830c2),(143,p 0xb94941120e610728d24418820c2),(714,p 0xb94941120e60e728d24418820c2),(143,p 0xa94941120e60e728d24318818c2),(285,p 0xa92941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step34305 : Forces 14 118 11 [1,4,0,0,10,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step65466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65467⟩, step65468⟩, True.intro⟩, True.intro⟩, step65469⟩, True.intro⟩, step65470⟩, True.intro⟩, step65471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34306 : Forces 14 118 11 [1,4,0,0,0,3,10,6,0,8,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step34307 : Forces 14 118 11 [1,4,0,0,0,3,0,6,10,8,0,7,2] [] Required := by
  refine priced 10001 [(435,p 0x6cd5a86ad235682e51cc4d134618830c2),(217,p 0x6cd5a86ad235682a51cc44d34618830c2),(109,p 0x6cd5a86ad22d682649cc3cd24418820c2),(163,p 0x1b2d6a2649cc34924418820c2)] ?_
  decide +kernel

theorem step34308 : Forces 14 118 11 [1,4,0,0,0,3,0,6,0,8,10,7,2] [] Required := by
  refine priced 9999 [(96,p 0x1b35283259cc55134618830c2),(192,p 0x1729282641cc44d24418820c2),(1058,p 0x1729282241cc3cd24418820c2),(192,p 0x1729282241cc3cd24318818c2),(193,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step18232 : Forces 14 118 10 [1,4,0,0,0,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step34302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34303⟩, step34304⟩, step34305⟩, True.intro⟩, step34306⟩, True.intro⟩, step34307⟩, True.intro⟩, step34308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9041 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,8,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18232
  decide +kernel

theorem step34309 : Forces 14 118 11 [1,4,0,0,0,3,0,6,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step34310 : Forces 14 118 11 [1,4,10,0,0,3,0,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step65472 : Forces 14 118 12 [1,4,0,10,0,3,0,6,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step65473 : Forces 14 118 12 [1,4,11,10,0,3,0,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65474 : Forces 14 118 12 [1,4,0,10,11,3,0,6,0,0,8,7,2] [] Required := by
  refine priced 10005 [(423,p 0x1b6cd4a0a94730939441c834618830c2),(305,p 0x1b64b4a0992730839439c834618830c2),(211,p 0xdaa4a5044839839ca24318818c2),(141,p 0xba64a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step65475 : Forces 14 118 12 [1,4,0,10,0,3,11,6,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step65476 : Forces 14 118 12 [1,4,0,10,0,3,0,6,11,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step65477 : Forces 14 118 12 [1,4,0,10,0,3,0,6,0,11,8,7,2] [] Required := by
  refine priced 10002 [(238,p 0xd9a941528e626414834618830c2),(476,p 0xb94941320e622314824418820c2),(715,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step34311 : Forces 14 118 11 [1,4,0,10,0,3,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step65472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65473⟩, True.intro⟩, step65474⟩, True.intro⟩, step65475⟩, True.intro⟩, step65476⟩, step65477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65478 : Forces 14 118 12 [1,4,0,0,10,3,0,6,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step65479 : Forces 14 118 12 [1,4,11,0,10,3,0,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65480 : Forces 14 118 12 [1,4,0,11,10,3,0,6,0,0,8,7,2] [] Required := by
  refine priced 10005 [(423,p 0x1b6cd4a0a94730939441c834618830c2),(305,p 0x1b64b4a0992730839439c834618830c2),(211,p 0xdaa4a5044839839ca24318818c2),(141,p 0xba64a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step65481 : Forces 14 118 12 [1,4,0,0,10,3,11,6,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step65482 : Forces 14 118 12 [1,4,0,0,10,3,0,6,11,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step65483 : Forces 14 118 12 [1,4,0,0,10,3,0,6,0,11,8,7,2] [] Required := by
  refine priced 10 [(1,p 0xb94941120e60e728d24418820c2),(1,p 0xb94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step34312 : Forces 14 118 11 [1,4,0,0,10,3,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step65478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65479⟩, step65480⟩, True.intro⟩, True.intro⟩, step65481⟩, True.intro⟩, step65482⟩, step65483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34313 : Forces 14 118 11 [1,4,0,0,0,3,10,6,0,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b54a4a04a4e3cd24418820c2),(1,p 0xba64a503491c318818c2),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step65484 : Forces 14 118 12 [1,4,0,0,0,3,0,6,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step65485 : Forces 14 118 12 [1,4,11,0,0,3,0,6,10,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step112320 : Forces 14 118 13 [1,4,0,11,0,3,0,6,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112321 : Forces 14 118 13 [1,4,12,11,0,3,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112322 : Forces 14 118 13 [1,4,0,11,12,3,0,6,10,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112323 : Forces 14 118 13 [1,4,0,11,0,3,12,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112324 : Forces 14 118 13 [1,4,0,11,0,3,0,6,10,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65486 : Forces 14 118 12 [1,4,0,11,0,3,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step112320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112321⟩, True.intro⟩, step112322⟩, True.intro⟩, step112323⟩, True.intro⟩, True.intro⟩, step112324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65487 : Forces 14 118 12 [1,4,0,0,11,3,0,6,10,0,8,7,2] [] Required := by
  refine priced 5002 [(345,p 0x1b35491aa41528e612729134618830c2),(172,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step65488 : Forces 14 118 12 [1,4,0,0,0,3,11,6,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step65489 : Forces 14 118 12 [1,4,0,0,0,3,0,6,10,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34314 : Forces 14 118 11 [1,4,0,0,0,3,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step65484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65485⟩, step65486⟩, step65487⟩, True.intro⟩, step65488⟩, True.intro⟩, True.intro⟩, step65489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34315 : Forces 14 118 11 [1,4,0,0,0,3,0,6,0,10,8,7,2] [] Required := by
  refine priced 9999 [(96,p 0x1b35283259cc55134618830c2),(192,p 0x1729282641cc44d24418820c2),(1058,p 0x1729282241cc3cd24418820c2),(192,p 0x1729282241cc3cd24318818c2),(193,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step18233 : Forces 14 118 10 [1,4,0,0,0,3,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step34309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34310⟩, step34311⟩, step34312⟩, True.intro⟩, step34313⟩, True.intro⟩, step34314⟩, step34315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9042 : Forces 14 118 9 [1,4,0,0,0,3,0,6,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step18233
  decide +kernel

theorem step3777 : Forces 14 118 8 [1,4,0,0,0,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step9035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9036⟩, step9037⟩, step9038⟩, True.intro⟩, step9039⟩, True.intro⟩, step9040⟩, step9041⟩, step9042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3778 : Forces 14 118 8 [1,4,0,0,0,3,0,0,6,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa49cc44f34518828c2),(2,p 0x6db6ca524aa641cc3cd24418820c2),(2,p 0x1b6ca5289a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3779 : Forces 14 118 8 [1,4,7,0,0,3,0,0,6,0,0,0,2] [] Required := by
  refine priced 10001 [(497,p 0x36db66a925d528e62678c41862083102),(31,p 0x36db65a9255324e61e58841842082102),(590,p 0x36dae52924d11ce61a48841842082102),(714,p 0x36daa52924cf1ce61a2108),(311,p 0x36baa52924cf1ce6162108)] ?_
  decide +kernel

end Pure14L118
