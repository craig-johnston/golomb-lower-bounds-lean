import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7897 : Forces 14 118 9 [1,3,0,0,0,0,0,6,5,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step7898 : Forces 14 118 9 [1,3,8,0,0,0,0,6,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step30003 : Forces 14 118 11 [1,3,0,8,0,0,0,6,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step30004 : Forces 14 118 11 [1,3,10,8,0,0,0,6,5,0,0,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xdae529229482689a2948),(1428,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step30005 : Forces 14 118 11 [1,3,0,8,10,0,0,6,5,0,0,7,2] [] Required := by
  refine priced 10003 [(571,p 0x6db35491aa4154c9314418834618830c2),(96,p 0x6db354916a4154c831439882c518828c2),(381,p 0x36b94a48a52099e318a24418820c2),(666,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step95510 : Forces 14 118 13 [1,3,0,8,0,10,0,6,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95511 : Forces 14 118 13 [1,3,12,8,0,10,0,6,5,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a4131ce61a3148)] ?_
  decide +kernel

theorem step95512 : Forces 14 118 13 [1,3,0,8,12,10,0,6,5,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step95513 : Forces 14 118 13 [1,3,0,8,0,10,12,6,5,0,0,7,2] [] Required := by
  refine priced 10005 [(556,p 0x36d9aa48d5205a8e294626414834618830c2),(185,p 0xdae5a9229481a294824418820c2),(370,p 0x6d529491a294824418820c2)] ?_
  decide +kernel

theorem step95514 : Forces 14 118 13 [1,3,0,8,0,10,0,6,5,12,0,7,2] [] Required := by
  refine priced 5000 [(222,p 0x366ad435691ab41728e626414834618830c2),(167,p 0x366ad4356916b41524e61e31482c518828c2),(111,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step137608 : Forces 14 118 14 [1,3,0,8,0,10,0,6,5,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137609 : Forces 14 118 14 [1,3,13,8,0,10,0,6,5,0,12,7,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step137610 : Forces 14 118 14 [1,3,0,8,13,10,0,6,5,0,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step137611 : Forces 14 118 14 [1,3,0,8,0,10,13,6,5,0,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step137612 : Forces 14 118 14 [1,3,0,8,0,10,0,6,5,13,12,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95515 : Forces 14 118 13 [1,3,0,8,0,10,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step137608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137609⟩, True.intro⟩, step137610⟩, True.intro⟩, step137611⟩, True.intro⟩, True.intro⟩, step137612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55411 : Forces 14 118 12 [1,3,0,8,0,10,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95511⟩, True.intro⟩, step95512⟩, True.intro⟩, step95513⟩, True.intro⟩, True.intro⟩, step95514⟩, step95515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30006 : Forces 14 118 11 [1,3,0,8,0,10,0,6,5,0,0,7,2] [] Required := by
  refine advance 7 9 ?_ step55411
  decide +kernel

theorem step30007 : Forces 14 118 11 [1,3,0,8,0,0,10,6,5,0,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x6db35491aa40b51caa6494834618830c2),(166,p 0x6db35491aa40b51caa6414834518828c2),(834,p 0x36b94a48a52089a294824418820c2),(55,p 0x2d6b1a294a),(834,p 0xb5ac294a)] ?_
  decide +kernel

theorem step30008 : Forces 14 118 11 [1,3,0,8,0,0,0,6,5,10,0,7,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step95516 : Forces 14 118 13 [1,3,0,8,0,0,0,6,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step95517 : Forces 14 118 13 [1,3,12,8,0,0,0,6,5,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x2e52922948267962948)] ?_
  decide +kernel

theorem step137613 : Forces 14 118 14 [1,3,0,8,12,0,0,6,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step137614 : Forces 14 118 14 [1,3,13,8,12,0,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163625 : Forces 14 118 15 [1,3,0,8,12,13,0,6,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163626 : Forces 14 118 15 [1,3,14,8,12,13,0,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163627 : Forces 14 118 15 [1,3,0,8,12,13,14,6,5,0,10,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163628 : Forces 14 118 15 [1,3,0,8,12,13,0,6,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137615 : Forces 14 118 14 [1,3,0,8,12,13,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163627⟩, True.intro⟩, True.intro⟩, step163628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137616 : Forces 14 118 14 [1,3,0,8,12,0,13,6,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137617 : Forces 14 118 14 [1,3,0,8,12,0,0,6,5,13,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step95518 : Forces 14 118 13 [1,3,0,8,12,0,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137614⟩, True.intro⟩, True.intro⟩, step137615⟩, step137616⟩, True.intro⟩, True.intro⟩, step137617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137618 : Forces 14 118 14 [1,3,0,8,0,12,0,6,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137619 : Forces 14 118 14 [1,3,13,8,0,12,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163629 : Forces 14 118 15 [1,3,0,8,13,12,0,6,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163630 : Forces 14 118 15 [1,3,14,8,13,12,0,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163631 : Forces 14 118 15 [1,3,0,8,13,12,14,6,5,0,10,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163632 : Forces 14 118 15 [1,3,0,8,13,12,0,6,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137620 : Forces 14 118 14 [1,3,0,8,13,12,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163631⟩, True.intro⟩, True.intro⟩, step163632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137621 : Forces 14 118 14 [1,3,0,8,0,12,13,6,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137622 : Forces 14 118 14 [1,3,0,8,0,12,0,6,5,13,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95519 : Forces 14 118 13 [1,3,0,8,0,12,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137619⟩, True.intro⟩, step137620⟩, True.intro⟩, step137621⟩, True.intro⟩, True.intro⟩, step137622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137623 : Forces 14 118 14 [1,3,0,8,0,0,12,6,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step137624 : Forces 14 118 14 [1,3,13,8,0,0,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163633 : Forces 14 118 15 [1,3,0,8,13,0,12,6,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163634 : Forces 14 118 15 [1,3,14,8,13,0,12,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174834 : Forces 14 118 16 [1,3,0,8,13,14,12,6,5,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174835 : Forces 14 118 16 [1,3,15,8,13,14,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174836 : Forces 14 118 16 [1,3,0,8,13,14,12,6,5,15,10,7,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step163635 : Forces 14 118 15 [1,3,0,8,13,14,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step174834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163636 : Forces 14 118 15 [1,3,0,8,13,0,12,6,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137625 : Forces 14 118 14 [1,3,0,8,13,0,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163634⟩, True.intro⟩, True.intro⟩, step163635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163637 : Forces 14 118 15 [1,3,0,8,0,13,12,6,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163638 : Forces 14 118 15 [1,3,14,8,0,13,12,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174837 : Forces 14 118 16 [1,3,0,8,14,13,12,6,5,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174838 : Forces 14 118 16 [1,3,15,8,14,13,12,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174839 : Forces 14 118 16 [1,3,0,8,14,13,12,6,5,15,10,7,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step163639 : Forces 14 118 15 [1,3,0,8,14,13,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step174837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163640 : Forces 14 118 15 [1,3,0,8,0,13,12,6,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137626 : Forces 14 118 14 [1,3,0,8,0,13,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163638⟩, True.intro⟩, step163639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137627 : Forces 14 118 14 [1,3,0,8,0,0,12,6,5,13,10,7,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step95520 : Forces 14 118 13 [1,3,0,8,0,0,12,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137624⟩, True.intro⟩, step137625⟩, step137626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95521 : Forces 14 118 13 [1,3,0,8,0,0,0,6,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55412 : Forces 14 118 12 [1,3,0,8,0,0,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95517⟩, True.intro⟩, step95518⟩, step95519⟩, step95520⟩, True.intro⟩, True.intro⟩, step95521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30009 : Forces 14 118 11 [1,3,0,8,0,0,0,6,5,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step55412
  decide +kernel

theorem step16242 : Forces 14 118 10 [1,3,0,8,0,0,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step30003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30004⟩, True.intro⟩, step30005⟩, step30006⟩, step30007⟩, True.intro⟩, True.intro⟩, step30008⟩, step30009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7899 : Forces 14 118 9 [1,3,0,8,0,0,0,6,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16242
  decide +kernel

theorem step30010 : Forces 14 118 11 [1,3,0,0,8,0,0,6,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step30011 : Forces 14 118 11 [1,3,10,0,8,0,0,6,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step30012 : Forces 14 118 11 [1,3,0,10,8,0,0,6,5,0,0,7,2] [] Required := by
  refine priced 10003 [(465,p 0x6db35491aa4154c9314418834618830c2),(233,p 0x6db354918a4154c931439882c518828c2),(581,p 0x1b54a52499a318a24318818c2),(116,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step30013 : Forces 14 118 11 [1,3,0,0,8,10,0,6,5,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x1b54a52498e730b1c318818c2)] ?_
  decide +kernel

theorem step30014 : Forces 14 118 11 [1,3,0,0,8,0,10,6,5,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628f2c518828c2),(1,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step30015 : Forces 14 118 11 [1,3,0,0,8,0,0,6,5,10,0,7,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step30016 : Forces 14 118 11 [1,3,0,0,8,0,0,6,5,0,10,7,2] [] Required := by
  refine priced 10004 [(690,p 0x366a9235482a992628f34518828c2),(1034,p 0x294a2268c628b1c318818c2),(345,p 0x3c63182108)] ?_
  decide +kernel

theorem step16243 : Forces 14 118 10 [1,3,0,0,8,0,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step30010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30011⟩, step30012⟩, True.intro⟩, step30013⟩, step30014⟩, True.intro⟩, True.intro⟩, step30015⟩, step30016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7900 : Forces 14 118 9 [1,3,0,0,8,0,0,6,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16243
  decide +kernel

theorem step30017 : Forces 14 118 11 [1,3,0,0,0,8,0,6,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30018 : Forces 14 118 11 [1,3,10,0,0,8,0,6,5,0,0,7,2] [] Required := by
  refine priced 9996 [(571,p 0x6db35491aa41528e62678c41862083102),(286,p 0x6d7294914a41320e61a58841842082102),(857,p 0x32529420e7162108),(286,p 0x2d6b162108)] ?_
  decide +kernel

theorem step95522 : Forces 14 118 13 [1,3,0,10,0,8,0,6,5,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95523 : Forces 14 118 13 [1,3,12,10,0,8,0,6,5,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a4131ce61a3148)] ?_
  decide +kernel

theorem step95524 : Forces 14 118 13 [1,3,0,10,12,8,0,6,5,0,0,7,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step95525 : Forces 14 118 13 [1,3,0,10,0,8,12,6,5,0,0,7,2] [] Required := by
  refine priced 10005 [(556,p 0x36d9aa48d5205a8e294626414834618830c2),(185,p 0xdae5a9229481a294824418820c2),(370,p 0x6d529491a294824418820c2)] ?_
  decide +kernel

theorem step95526 : Forces 14 118 13 [1,3,0,10,0,8,0,6,5,12,0,7,2] [] Required := by
  refine priced 5000 [(222,p 0x366ad435691ab41728e626414834618830c2),(167,p 0x366ad4356916b41524e61e31482c518828c2),(111,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step137628 : Forces 14 118 14 [1,3,0,10,0,8,0,6,5,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137629 : Forces 14 118 14 [1,3,13,10,0,8,0,6,5,0,12,7,2] [] Required := by
  refine priced 10001 [(476,p 0xd9aa48d520a9273131ca40c51862883142),(476,p 0x17294914a41320e61a3148),(477,p 0x17294914a41320e61a2948)] ?_
  decide +kernel

theorem step137630 : Forces 14 118 14 [1,3,0,10,13,8,0,6,5,0,12,7,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step137631 : Forces 14 118 14 [1,3,0,10,0,8,13,6,5,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step137632 : Forces 14 118 14 [1,3,0,10,0,8,0,6,5,13,12,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95527 : Forces 14 118 13 [1,3,0,10,0,8,0,6,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step137628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137629⟩, True.intro⟩, step137630⟩, True.intro⟩, step137631⟩, True.intro⟩, True.intro⟩, step137632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55413 : Forces 14 118 12 [1,3,0,10,0,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step95522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95523⟩, True.intro⟩, step95524⟩, True.intro⟩, step95525⟩, True.intro⟩, True.intro⟩, step95526⟩, step95527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30019 : Forces 14 118 11 [1,3,0,10,0,8,0,6,5,0,0,7,2] [] Required := by
  refine advance 7 9 ?_ step55413
  decide +kernel

theorem step30020 : Forces 14 118 11 [1,3,0,0,10,8,0,6,5,0,0,7,2] [] Required := by
  refine priced 10001 [(235,p 0x6db35491aa41728e612729134618830c2),(118,p 0x6db35491aa41524e612729134618830c2),(235,p 0x6db35491aa41524e612728f34618830c2),(118,p 0x6db354918a41524e612728f34618830c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step30021 : Forces 14 118 11 [1,3,0,0,0,8,10,6,5,0,0,7,2] [] Required := by
  refine priced 9997 [(256,p 0x6db35491aa40d51c5a8c5533c718838c2),(342,p 0x1b6cb52452903cd24418820c2),(428,p 0x1b5ca52452903cd24418820c2),(512,p 0xdaa52923491c318818c2),(257,p 0xb5ac2108)] ?_
  decide +kernel

theorem step30022 : Forces 14 118 11 [1,3,0,0,0,8,0,6,5,10,0,7,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step95528 : Forces 14 118 13 [1,3,0,0,0,8,0,6,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step95529 : Forces 14 118 13 [1,3,12,0,0,8,0,6,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step137633 : Forces 14 118 14 [1,3,0,12,0,8,0,6,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137634 : Forces 14 118 14 [1,3,13,12,0,8,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163641 : Forces 14 118 15 [1,3,0,12,13,8,0,6,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163642 : Forces 14 118 15 [1,3,14,12,13,8,0,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163643 : Forces 14 118 15 [1,3,0,12,13,8,14,6,5,0,10,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163644 : Forces 14 118 15 [1,3,0,12,13,8,0,6,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137635 : Forces 14 118 14 [1,3,0,12,13,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163643⟩, True.intro⟩, True.intro⟩, step163644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137636 : Forces 14 118 14 [1,3,0,12,0,8,13,6,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137637 : Forces 14 118 14 [1,3,0,12,0,8,0,6,5,13,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95530 : Forces 14 118 13 [1,3,0,12,0,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137634⟩, True.intro⟩, step137635⟩, True.intro⟩, step137636⟩, True.intro⟩, True.intro⟩, step137637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137638 : Forces 14 118 14 [1,3,0,0,12,8,0,6,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step137639 : Forces 14 118 14 [1,3,13,0,12,8,0,6,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163645 : Forces 14 118 15 [1,3,0,13,12,8,0,6,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163646 : Forces 14 118 15 [1,3,14,13,12,8,0,6,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163647 : Forces 14 118 15 [1,3,0,13,12,8,14,6,5,0,10,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163648 : Forces 14 118 15 [1,3,0,13,12,8,0,6,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137640 : Forces 14 118 14 [1,3,0,13,12,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163647⟩, True.intro⟩, True.intro⟩, step163648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137641 : Forces 14 118 14 [1,3,0,0,12,8,13,6,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137642 : Forces 14 118 14 [1,3,0,0,12,8,0,6,5,13,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step95531 : Forces 14 118 13 [1,3,0,0,12,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137639⟩, step137640⟩, True.intro⟩, True.intro⟩, step137641⟩, True.intro⟩, True.intro⟩, step137642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95532 : Forces 14 118 13 [1,3,0,0,0,8,12,6,5,0,10,7,2] [] Required := by
  refine priced 9997 [(526,p 0x1b35491aa40b51c528c4d134518828c2),(527,p 0x2a52923491c318818c2),(1052,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95533 : Forces 14 118 13 [1,3,0,0,0,8,0,6,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55414 : Forces 14 118 12 [1,3,0,0,0,8,0,6,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95529⟩, step95530⟩, step95531⟩, True.intro⟩, step95532⟩, True.intro⟩, True.intro⟩, step95533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30023 : Forces 14 118 11 [1,3,0,0,0,8,0,6,5,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step55414
  decide +kernel

theorem step16244 : Forces 14 118 10 [1,3,0,0,0,8,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step30017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30018⟩, step30019⟩, step30020⟩, True.intro⟩, step30021⟩, True.intro⟩, True.intro⟩, step30022⟩, step30023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7901 : Forces 14 118 9 [1,3,0,0,0,8,0,6,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16244
  decide +kernel

theorem step7902 : Forces 14 118 9 [1,3,0,0,0,0,8,6,5,0,0,7,2] [] Required := by
  refine priced 9999 [(256,p 0xdb66a922d4816a3934cf2c518828c2),(513,p 0xdb66a922d4814a3934cf2c518828c2),(128,p 0x6d7294914a4133cb24418820c2),(257,p 0x36a94a49134b24418820c2),(256,p 0xd94a50f2c91c318818c2),(128,p 0x2108)] ?_
  decide +kernel

theorem step7903 : Forces 14 118 9 [1,3,0,0,0,0,0,6,5,8,0,7,2] [] Required := by
  refine priced 10000 [(444,p 0xd9ab50d5a46ad05d54d134618830c2),(167,p 0xd9ab50d5a46ad055544d2c518828c2),(56,p 0xd9ab50c5a45ad055544d2c518828c2),(166,p 0xd9ab50c5a45ad055334d2c518828c2),(56,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step30024 : Forces 14 118 11 [1,3,0,0,0,0,0,6,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step30025 : Forces 14 118 11 [1,3,10,0,0,0,0,6,5,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step95534 : Forces 14 118 13 [1,3,0,10,0,0,0,6,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step95535 : Forces 14 118 13 [1,3,12,10,0,0,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137643 : Forces 14 118 14 [1,3,0,10,12,0,0,6,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step137644 : Forces 14 118 14 [1,3,13,10,12,0,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163649 : Forces 14 118 15 [1,3,0,10,12,13,0,6,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163650 : Forces 14 118 15 [1,3,14,10,12,13,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163651 : Forces 14 118 15 [1,3,0,10,12,13,14,6,5,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163652 : Forces 14 118 15 [1,3,0,10,12,13,0,6,5,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step137645 : Forces 14 118 14 [1,3,0,10,12,13,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163651⟩, True.intro⟩, True.intro⟩, step163652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137646 : Forces 14 118 14 [1,3,0,10,12,0,13,6,5,0,8,7,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520528e4c831439882c518828c2),(1333,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step137647 : Forces 14 118 14 [1,3,0,10,12,0,0,6,5,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step95536 : Forces 14 118 13 [1,3,0,10,12,0,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137644⟩, True.intro⟩, True.intro⟩, step137645⟩, step137646⟩, True.intro⟩, True.intro⟩, step137647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137648 : Forces 14 118 14 [1,3,0,10,0,12,0,6,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137649 : Forces 14 118 14 [1,3,13,10,0,12,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163653 : Forces 14 118 15 [1,3,0,10,13,12,0,6,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163654 : Forces 14 118 15 [1,3,14,10,13,12,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163655 : Forces 14 118 15 [1,3,0,10,13,12,14,6,5,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163656 : Forces 14 118 15 [1,3,0,10,13,12,0,6,5,14,8,7,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step137650 : Forces 14 118 14 [1,3,0,10,13,12,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163655⟩, True.intro⟩, True.intro⟩, step163656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163657 : Forces 14 118 15 [1,3,0,10,0,12,13,6,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163658 : Forces 14 118 15 [1,3,14,10,0,12,13,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163659 : Forces 14 118 15 [1,3,0,10,14,12,13,6,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step163660 : Forces 14 118 15 [1,3,0,10,0,12,13,6,5,14,8,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step137651 : Forces 14 118 14 [1,3,0,10,0,12,13,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163658⟩, True.intro⟩, step163659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137652 : Forces 14 118 14 [1,3,0,10,0,12,0,6,5,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95537 : Forces 14 118 13 [1,3,0,10,0,12,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137649⟩, True.intro⟩, step137650⟩, True.intro⟩, step137651⟩, True.intro⟩, True.intro⟩, step137652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95538 : Forces 14 118 13 [1,3,0,10,0,0,12,6,5,0,8,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa40a51c9a639482c518828c2),(1333,p 0x294a1a294a1c318818c2),(1333,p 0x1a294a)] ?_
  decide +kernel

theorem step95539 : Forces 14 118 13 [1,3,0,10,0,0,0,6,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55415 : Forces 14 118 12 [1,3,0,10,0,0,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95535⟩, True.intro⟩, step95536⟩, step95537⟩, step95538⟩, True.intro⟩, True.intro⟩, step95539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30026 : Forces 14 118 11 [1,3,0,10,0,0,0,6,5,0,8,7,2] [] Required := by
  refine advance 7 9 ?_ step55415
  decide +kernel

theorem step30027 : Forces 14 118 11 [1,3,0,0,10,0,0,6,5,0,8,7,2] [] Required := by
  refine priced 10004 [(690,p 0x366a9235482a992628f34518828c2),(1034,p 0x294a2268c628b1c318818c2),(345,p 0x3c63182108)] ?_
  decide +kernel

theorem step95540 : Forces 14 118 13 [1,3,0,0,0,10,0,6,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step95541 : Forces 14 118 13 [1,3,12,0,0,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137653 : Forces 14 118 14 [1,3,0,12,0,10,0,6,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137654 : Forces 14 118 14 [1,3,13,12,0,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163661 : Forces 14 118 15 [1,3,0,12,13,10,0,6,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163662 : Forces 14 118 15 [1,3,14,12,13,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163663 : Forces 14 118 15 [1,3,0,12,13,10,14,6,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163664 : Forces 14 118 15 [1,3,0,12,13,10,0,6,5,14,8,7,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step137655 : Forces 14 118 14 [1,3,0,12,13,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163663⟩, True.intro⟩, True.intro⟩, step163664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163665 : Forces 14 118 15 [1,3,0,12,0,10,13,6,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163666 : Forces 14 118 15 [1,3,14,12,0,10,13,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163667 : Forces 14 118 15 [1,3,0,12,14,10,13,6,5,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step163668 : Forces 14 118 15 [1,3,0,12,0,10,13,6,5,14,8,7,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step137656 : Forces 14 118 14 [1,3,0,12,0,10,13,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163666⟩, True.intro⟩, step163667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137657 : Forces 14 118 14 [1,3,0,12,0,10,0,6,5,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95542 : Forces 14 118 13 [1,3,0,12,0,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137654⟩, True.intro⟩, step137655⟩, True.intro⟩, step137656⟩, True.intro⟩, True.intro⟩, step137657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137658 : Forces 14 118 14 [1,3,0,0,12,10,0,6,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step137659 : Forces 14 118 14 [1,3,13,0,12,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163669 : Forces 14 118 15 [1,3,0,13,12,10,0,6,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163670 : Forces 14 118 15 [1,3,14,13,12,10,0,6,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163671 : Forces 14 118 15 [1,3,0,13,12,10,14,6,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163672 : Forces 14 118 15 [1,3,0,13,12,10,0,6,5,14,8,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step137660 : Forces 14 118 14 [1,3,0,13,12,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163671⟩, True.intro⟩, True.intro⟩, step163672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137661 : Forces 14 118 14 [1,3,0,0,12,10,13,6,5,0,8,7,2] [] Required := by
  refine priced 10004 [(667,p 0x366a92354814a38f2c518828c2),(1333,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step137662 : Forces 14 118 14 [1,3,0,0,12,10,0,6,5,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step95543 : Forces 14 118 13 [1,3,0,0,12,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137659⟩, step137660⟩, True.intro⟩, True.intro⟩, step137661⟩, True.intro⟩, True.intro⟩, step137662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95544 : Forces 14 118 13 [1,3,0,0,0,10,12,6,5,0,8,7,2] [] Required := by
  refine priced 9997 [(526,p 0x1b35491aa40b51c528c4d134518828c2),(527,p 0x2a52923491c318818c2),(1052,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95545 : Forces 14 118 13 [1,3,0,0,0,10,0,6,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55416 : Forces 14 118 12 [1,3,0,0,0,10,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95541⟩, step95542⟩, step95543⟩, True.intro⟩, step95544⟩, True.intro⟩, True.intro⟩, step95545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30028 : Forces 14 118 11 [1,3,0,0,0,10,0,6,5,0,8,7,2] [] Required := by
  refine advance 7 9 ?_ step55416
  decide +kernel

theorem step30029 : Forces 14 118 11 [1,3,0,0,0,0,10,6,5,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a59218c6)] ?_
  decide +kernel

theorem step30030 : Forces 14 118 11 [1,3,0,0,0,0,0,6,5,10,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16245 : Forces 14 118 10 [1,3,0,0,0,0,0,6,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step30024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30025⟩, step30026⟩, step30027⟩, step30028⟩, step30029⟩, True.intro⟩, True.intro⟩, step30030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7904 : Forces 14 118 9 [1,3,0,0,0,0,0,6,5,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step16245
  decide +kernel

theorem step3335 : Forces 14 118 8 [1,3,0,0,0,0,0,6,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step7897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7898⟩, step7899⟩, step7900⟩, step7901⟩, step7902⟩, True.intro⟩, True.intro⟩, step7903⟩, step7904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1507 : Forces 14 118 7 [1,3,0,0,0,0,0,0,5,6,0,0,2] [] Required := by
  refine priced 10002 [(27,p 0x6db356a1ab49b5d554f34618830c2),(438,p 0x6db356a1ab49755544f34518828c2),(411,p 0x6db356a1ab4975533cd34518828c2),(109,p 0x6db356a1ab4955533cb24418820c2),(178,p 0xd96b5913cd2c91c318818c2),(465,p 0xd63079a294a)] ?_
  decide +kernel

theorem step3336 : Forces 14 118 8 [1,3,0,0,0,0,0,0,5,0,6,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cd9aa49755344f34518828c2),(2,p 0x6cd62cd94a4954d13cd24418820c2),(2,p 0x1b358b14a51344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3337 : Forces 14 118 8 [1,3,7,0,0,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(161,p 0x366b166cd524baa9a668c41862083102),(323,p 0x366b166cd524ba69a268c41852082902),(645,p 0x366b165cb5249a679e58841842082102),(806,p 0xd9ac59729492689e6922106),(162,p 0x358c2679a294a)] ?_
  decide +kernel

end Pure14L118
