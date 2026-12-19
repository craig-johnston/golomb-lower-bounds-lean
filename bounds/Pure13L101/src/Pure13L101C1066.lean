import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step15460 : Forces 13 101 8 [1,0,3,0,0,0,0,0,0,5,4,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f1483162882),(1,p 0x6534d13cd1083122082),(1,p 0x134d13cd14840e1882)] ?_
  decide +kernel

theorem step15461 : Forces 13 101 8 [1,7,3,0,0,0,0,0,0,5,4,2] [] Required := by
  refine collision 0 3 9 12 11 ?_
  decide +kernel

theorem step15462 : Forces 13 101 8 [1,0,3,7,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10002 [(714,p 0x32ca689e314818a3162882),(715,p 0x329a289a314814a3122082),(1428,p 0x89e318c)] ?_
  decide +kernel

theorem step34669 : Forces 13 101 9 [1,0,3,0,7,0,0,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step34670 : Forces 13 101 9 [1,8,3,0,7,0,0,0,0,5,4,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step34671 : Forces 13 101 9 [1,0,3,8,7,0,0,0,0,5,4,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step34672 : Forces 13 101 9 [1,0,3,0,7,8,0,0,0,5,4,2] [] Required := by
  refine priced 10001 [(833,p 0x194d120e60e728d14830e1882),(834,p 0x194d11ce60e728b14830e1882),(833,p 0xaa288e730b10830e1882),(2500,p 0x4210)] ?_
  decide +kernel

theorem step34673 : Forces 13 101 9 [1,0,3,0,7,0,8,0,0,5,4,2] [] Required := by
  refine priced 10001 [(833,p 0x194c841c88e628b14830e1882),(834,p 0x194c841c78e628b14830e1882),(833,p 0x1544841c78c628b14830e1882),(2500,p 0x4210)] ?_
  decide +kernel

theorem step133614 : Forces 13 101 11 [1,0,3,0,7,0,0,8,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step133615 : Forces 13 101 11 [1,10,3,0,7,0,0,8,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step133616 : Forces 13 101 11 [1,0,3,10,7,0,0,8,0,5,4,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step301702 : Forces 13 101 13 [1,0,3,0,7,10,0,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step301703 : Forces 13 101 13 [1,12,3,0,7,10,0,8,0,5,4,2] [] Required := by
  refine priced 9999 [(370,p 0x64b4a0890730739468a41842082102),(741,p 0xc9494111ce6122106),(2963,p 0x4a5220e7122106)] ?_
  decide +kernel

theorem step301704 : Forces 13 101 13 [1,0,3,12,7,10,0,8,0,5,4,2] [] Required := by
  refine priced 20 [(2,p 0x1931282641cc20e5162882),(1,p 0x1494911ce60e1882)] ?_
  decide +kernel

theorem step376389 : Forces 13 101 14 [1,0,3,0,7,10,12,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376390 : Forces 13 101 14 [1,13,3,0,7,10,12,8,0,5,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step376391 : Forces 13 101 14 [1,0,3,13,7,10,12,8,0,5,4,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step376392 : Forces 13 101 14 [1,0,3,0,7,10,12,8,13,5,4,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step301705 : Forces 13 101 13 [1,0,3,0,7,10,12,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step376389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376390⟩, True.intro⟩, step376391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301706 : Forces 13 101 13 [1,0,3,0,7,10,0,8,12,5,4,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step209565 : Forces 13 101 12 [1,0,3,0,7,10,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step301702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301703⟩, True.intro⟩, step301704⟩, True.intro⟩, True.intro⟩, step301705⟩, True.intro⟩, step301706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133617 : Forces 13 101 11 [1,0,3,0,7,10,0,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209565
  decide +kernel

theorem step301707 : Forces 13 101 13 [1,0,3,0,7,0,10,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301708 : Forces 13 101 13 [1,12,3,0,7,0,10,8,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x14948d18c5122106)] ?_
  decide +kernel

theorem step301709 : Forces 13 101 13 [1,0,3,12,7,0,10,8,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314318818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step376393 : Forces 13 101 14 [1,0,3,0,7,12,10,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376394 : Forces 13 101 14 [1,13,3,0,7,12,10,8,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step376395 : Forces 13 101 14 [1,0,3,13,7,12,10,8,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step376396 : Forces 13 101 14 [1,0,3,0,7,12,10,8,13,5,4,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step301710 : Forces 13 101 13 [1,0,3,0,7,12,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step376393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376394⟩, True.intro⟩, step376395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301711 : Forces 13 101 13 [1,0,3,0,7,0,10,8,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step209566 : Forces 13 101 12 [1,0,3,0,7,0,10,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step301707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301708⟩, True.intro⟩, step301709⟩, True.intro⟩, step301710⟩, True.intro⟩, True.intro⟩, step301711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133618 : Forces 13 101 11 [1,0,3,0,7,0,10,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209566
  decide +kernel

theorem step133619 : Forces 13 101 11 [1,0,3,0,7,0,0,8,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step74034 : Forces 13 101 10 [1,0,3,0,7,0,0,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step133614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133615⟩, True.intro⟩, step133616⟩, True.intro⟩, step133617⟩, step133618⟩, True.intro⟩, step133619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34674 : Forces 13 101 9 [1,0,3,0,7,0,0,8,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step74034
  decide +kernel

theorem step34675 : Forces 13 101 9 [1,0,3,0,7,0,0,0,8,5,4,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step15463 : Forces 13 101 8 [1,0,3,0,7,0,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step34669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34670⟩, True.intro⟩, step34671⟩, True.intro⟩, step34672⟩, step34673⟩, step34674⟩, step34675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34676 : Forces 13 101 9 [1,0,3,0,0,7,0,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step34677 : Forces 13 101 9 [1,8,3,0,0,7,0,0,0,5,4,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step34678 : Forces 13 101 9 [1,0,3,8,0,7,0,0,0,5,4,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step34679 : Forces 13 101 9 [1,0,3,0,8,7,0,0,0,5,4,2] [] Required := by
  refine priced 10001 [(833,p 0x194d120e60e728d14830e1882),(834,p 0x194d11ce60e728b14830e1882),(833,p 0xaa288e730b10830e1882),(2500,p 0x4210)] ?_
  decide +kernel

theorem step133620 : Forces 13 101 11 [1,0,3,0,0,7,8,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step133621 : Forces 13 101 11 [1,10,3,0,0,7,8,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step133622 : Forces 13 101 11 [1,0,3,10,0,7,8,0,0,5,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step133623 : Forces 13 101 11 [1,0,3,0,10,7,8,0,0,5,4,2] [] Required := by
  refine priced 10000 [(333,p 0xcaa420e210610828d1883122082),(1334,p 0x653210710830b14830e1882),(666,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step301712 : Forces 13 101 13 [1,0,3,0,0,7,8,10,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step301713 : Forces 13 101 13 [1,12,3,0,0,7,8,10,0,5,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step301714 : Forces 13 101 13 [1,0,3,12,0,7,8,10,0,5,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step376397 : Forces 13 101 14 [1,0,3,0,12,7,8,10,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376398 : Forces 13 101 14 [1,13,3,0,12,7,8,10,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step376399 : Forces 13 101 14 [1,0,3,13,12,7,8,10,0,5,4,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step376400 : Forces 13 101 14 [1,0,3,0,12,7,8,10,13,5,4,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step301715 : Forces 13 101 13 [1,0,3,0,12,7,8,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step376397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376398⟩, True.intro⟩, step376399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301716 : Forces 13 101 13 [1,0,3,0,0,7,8,10,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step209567 : Forces 13 101 12 [1,0,3,0,0,7,8,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step301712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301713⟩, True.intro⟩, step301714⟩, step301715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133624 : Forces 13 101 11 [1,0,3,0,0,7,8,10,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209567
  decide +kernel

theorem step133625 : Forces 13 101 11 [1,0,3,0,0,7,8,0,10,5,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74035 : Forces 13 101 10 [1,0,3,0,0,7,8,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step133620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133621⟩, True.intro⟩, step133622⟩, step133623⟩, True.intro⟩, True.intro⟩, step133624⟩, step133625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34680 : Forces 13 101 9 [1,0,3,0,0,7,8,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step74035
  decide +kernel

theorem step34681 : Forces 13 101 9 [1,0,3,0,0,7,0,8,0,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step34682 : Forces 13 101 9 [1,0,3,0,0,7,0,0,8,5,4,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step15464 : Forces 13 101 8 [1,0,3,0,0,7,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step34676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34677⟩, True.intro⟩, step34678⟩, step34679⟩, True.intro⟩, step34680⟩, step34681⟩, step34682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34683 : Forces 13 101 9 [1,0,3,0,0,0,7,0,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step34684 : Forces 13 101 9 [1,8,3,0,0,0,7,0,0,5,4,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step34685 : Forces 13 101 9 [1,0,3,8,0,0,7,0,0,5,4,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step133626 : Forces 13 101 11 [1,0,3,0,8,0,7,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step133627 : Forces 13 101 11 [1,10,3,0,8,0,7,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step133628 : Forces 13 101 11 [1,0,3,10,8,0,7,0,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2520e44831439881cc3162882),(417,p 0x2e890838f18c50e1882),(417,p 0x9a2420e18c60e1882)] ?_
  decide +kernel

theorem step133629 : Forces 13 101 11 [1,0,3,0,8,10,7,0,0,5,4,2] [] Required := by
  refine priced 10000 [(333,p 0xcaa420e210610828d1883122082),(1334,p 0x653210710830b14830e1882),(666,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step301717 : Forces 13 101 13 [1,0,3,0,8,0,7,10,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301718 : Forces 13 101 13 [1,12,3,0,8,0,7,10,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x14948d18c5122106)] ?_
  decide +kernel

theorem step301719 : Forces 13 101 13 [1,0,3,12,8,0,7,10,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314318818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step376401 : Forces 13 101 14 [1,0,3,0,8,12,7,10,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376402 : Forces 13 101 14 [1,13,3,0,8,12,7,10,0,5,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step376403 : Forces 13 101 14 [1,0,3,13,8,12,7,10,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step376404 : Forces 13 101 14 [1,0,3,0,8,12,7,10,13,5,4,2] [] Required := by
  refine priced 10000 [(48,p 0x1120831a3082),(152,p 0xf1c831a3082),(19,p 0xf1c83162882),(419,p 0xd1883162882),(19,p 0xd1483162882),(114,p 0xb1483122082),(915,p 0x910830e1882)] ?_
  decide +kernel

theorem step301720 : Forces 13 101 13 [1,0,3,0,8,12,7,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step376401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376402⟩, True.intro⟩, step376403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301721 : Forces 13 101 13 [1,0,3,0,8,0,7,10,12,5,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step209568 : Forces 13 101 12 [1,0,3,0,8,0,7,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step301717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301718⟩, True.intro⟩, step301719⟩, True.intro⟩, step301720⟩, True.intro⟩, True.intro⟩, step301721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133630 : Forces 13 101 11 [1,0,3,0,8,0,7,10,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209568
  decide +kernel

theorem step133631 : Forces 13 101 11 [1,0,3,0,8,0,7,0,10,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step74036 : Forces 13 101 10 [1,0,3,0,8,0,7,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step133626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133627⟩, True.intro⟩, step133628⟩, True.intro⟩, step133629⟩, True.intro⟩, step133630⟩, step133631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34686 : Forces 13 101 9 [1,0,3,0,8,0,7,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step74036
  decide +kernel

theorem step133632 : Forces 13 101 11 [1,0,3,0,0,8,7,0,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step133633 : Forces 13 101 11 [1,10,3,0,0,8,7,0,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step133634 : Forces 13 101 11 [1,0,3,10,0,8,7,0,0,5,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step133635 : Forces 13 101 11 [1,0,3,0,10,8,7,0,0,5,4,2] [] Required := by
  refine priced 10000 [(333,p 0xcaa420e210610828d1883122082),(1334,p 0x653210710830b14830e1882),(666,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step301722 : Forces 13 101 13 [1,0,3,0,0,8,7,10,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step301723 : Forces 13 101 13 [1,12,3,0,0,8,7,10,0,5,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step301724 : Forces 13 101 13 [1,0,3,12,0,8,7,10,0,5,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step376405 : Forces 13 101 14 [1,0,3,0,12,8,7,10,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376406 : Forces 13 101 14 [1,13,3,0,12,8,7,10,0,5,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step376407 : Forces 13 101 14 [1,0,3,13,12,8,7,10,0,5,4,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step376408 : Forces 13 101 14 [1,0,3,0,12,8,7,10,13,5,4,2] [] Required := by
  refine priced 18 [(1,p 0xf1483162882),(1,p 0xd1083122082),(1,p 0x14840e1882)] ?_
  decide +kernel

theorem step301725 : Forces 13 101 13 [1,0,3,0,12,8,7,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step376405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376406⟩, True.intro⟩, step376407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301726 : Forces 13 101 13 [1,0,3,0,0,8,7,10,12,5,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step209569 : Forces 13 101 12 [1,0,3,0,0,8,7,10,0,5,4,2] [] Required := by
  refine splitGap ?_ step301722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301723⟩, True.intro⟩, step301724⟩, step301725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133636 : Forces 13 101 11 [1,0,3,0,0,8,7,10,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209569
  decide +kernel

theorem step133637 : Forces 13 101 11 [1,0,3,0,0,8,7,0,10,5,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74037 : Forces 13 101 10 [1,0,3,0,0,8,7,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step133632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133633⟩, True.intro⟩, step133634⟩, step133635⟩, True.intro⟩, True.intro⟩, step133636⟩, step133637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34687 : Forces 13 101 9 [1,0,3,0,0,8,7,0,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step74037
  decide +kernel

theorem step133638 : Forces 13 101 11 [1,0,3,0,0,0,7,8,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step133639 : Forces 13 101 11 [1,10,3,0,0,0,7,8,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step133640 : Forces 13 101 11 [1,0,3,10,0,0,7,8,0,5,4,2] [] Required := by
  refine priced 10002 [(682,p 0xc98940c49c9a239481ca3162882),(1136,p 0x12948f14a50e1882),(227,p 0x318c)] ?_
  decide +kernel

theorem step301727 : Forces 13 101 13 [1,0,3,0,10,0,7,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301728 : Forces 13 101 13 [1,12,3,0,10,0,7,8,0,5,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step301729 : Forces 13 101 13 [1,0,3,12,10,0,7,8,0,5,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step376409 : Forces 13 101 14 [1,0,3,0,10,12,7,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376410 : Forces 13 101 14 [1,13,3,0,10,12,7,8,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step417895 : Forces 13 101 15 [1,0,3,13,10,12,7,8,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step417896 : Forces 13 101 15 [1,14,3,13,10,12,7,8,0,5,4,2] [] Required := by
  refine collision 0 2 6 8 15 ?_
  decide +kernel

theorem step417897 : Forces 13 101 15 [1,0,3,13,10,12,7,8,14,5,4,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step376411 : Forces 13 101 14 [1,0,3,13,10,12,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step417895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step417896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376412 : Forces 13 101 14 [1,0,3,0,10,12,7,8,13,5,4,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step301730 : Forces 13 101 13 [1,0,3,0,10,12,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step376409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376410⟩, True.intro⟩, step376411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301731 : Forces 13 101 13 [1,0,3,0,10,0,7,8,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step209570 : Forces 13 101 12 [1,0,3,0,10,0,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step301727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301728⟩, True.intro⟩, step301729⟩, True.intro⟩, step301730⟩, True.intro⟩, True.intro⟩, step301731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133641 : Forces 13 101 11 [1,0,3,0,10,0,7,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209570
  decide +kernel

theorem step301732 : Forces 13 101 13 [1,0,3,0,0,10,7,8,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step301733 : Forces 13 101 13 [1,12,3,0,0,10,7,8,0,5,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step301734 : Forces 13 101 13 [1,0,3,12,0,10,7,8,0,5,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step376413 : Forces 13 101 14 [1,0,3,0,12,10,7,8,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376414 : Forces 13 101 14 [1,13,3,0,12,10,7,8,0,5,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step376415 : Forces 13 101 14 [1,0,3,13,12,10,7,8,0,5,4,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step376416 : Forces 13 101 14 [1,0,3,0,12,10,7,8,13,5,4,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step301735 : Forces 13 101 13 [1,0,3,0,12,10,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step376413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376414⟩, True.intro⟩, step376415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301736 : Forces 13 101 13 [1,0,3,0,0,10,7,8,12,5,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step209571 : Forces 13 101 12 [1,0,3,0,0,10,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step301732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301733⟩, True.intro⟩, step301734⟩, step301735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133642 : Forces 13 101 11 [1,0,3,0,0,10,7,8,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209571
  decide +kernel

theorem step133643 : Forces 13 101 11 [1,0,3,0,0,0,7,8,10,5,4,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step74038 : Forces 13 101 10 [1,0,3,0,0,0,7,8,0,5,4,2] [] Required := by
  refine splitGap ?_ step133638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133639⟩, True.intro⟩, step133640⟩, step133641⟩, step133642⟩, True.intro⟩, True.intro⟩, step133643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34688 : Forces 13 101 9 [1,0,3,0,0,0,7,8,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step74038
  decide +kernel

theorem step34689 : Forces 13 101 9 [1,0,3,0,0,0,7,0,8,5,4,2] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step15465 : Forces 13 101 8 [1,0,3,0,0,0,7,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step34683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34684⟩, True.intro⟩, step34685⟩, step34686⟩, step34687⟩, True.intro⟩, step34688⟩, step34689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34690 : Forces 13 101 9 [1,0,3,0,0,0,0,7,0,5,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step34691 : Forces 13 101 9 [1,8,3,0,0,0,0,7,0,5,4,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step34692 : Forces 13 101 9 [1,0,3,8,0,0,0,7,0,5,4,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step133644 : Forces 13 101 11 [1,0,3,0,8,0,0,7,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step133645 : Forces 13 101 11 [1,10,3,0,8,0,0,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step133646 : Forces 13 101 11 [1,0,3,10,8,0,0,7,0,5,4,2] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step301737 : Forces 13 101 13 [1,0,3,0,8,10,0,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step301738 : Forces 13 101 13 [1,12,3,0,8,10,0,7,0,5,4,2] [] Required := by
  refine priced 9999 [(370,p 0x64b4a0890730739468a41842082102),(741,p 0xc9494111ce6122106),(2963,p 0x4a5220e7122106)] ?_
  decide +kernel

theorem step301739 : Forces 13 101 13 [1,0,3,12,8,10,0,7,0,5,4,2] [] Required := by
  refine priced 20 [(2,p 0x1931282641cc20e5162882),(1,p 0x1494911ce60e1882)] ?_
  decide +kernel

theorem step376417 : Forces 13 101 14 [1,0,3,0,8,10,12,7,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376418 : Forces 13 101 14 [1,13,3,0,8,10,12,7,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step376419 : Forces 13 101 14 [1,0,3,13,8,10,12,7,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step376420 : Forces 13 101 14 [1,0,3,0,8,10,12,7,13,5,4,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step301740 : Forces 13 101 13 [1,0,3,0,8,10,12,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step376417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376418⟩, True.intro⟩, step376419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301741 : Forces 13 101 13 [1,0,3,0,8,10,0,7,12,5,4,2] [] Required := by
  refine priced 10000 [(48,p 0x1728e612729120831a3082),(104,p 0x1728e612728f1c831a3082),(48,p 0x1728e610728f1c831a3082),(19,p 0x1720e610728f1c83162882),(200,p 0x1720e610728d1883162882),(219,p 0x1520e610728d1883162882),(19,p 0x1120e60e728d1483162882),(95,p 0x1120e60e728b1483122082),(19,p 0x890730b1483122082),(915,p 0x88e730910830e1882)] ?_
  decide +kernel

theorem step209572 : Forces 13 101 12 [1,0,3,0,8,10,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step301737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301738⟩, True.intro⟩, step301739⟩, True.intro⟩, True.intro⟩, step301740⟩, True.intro⟩, step301741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133647 : Forces 13 101 11 [1,0,3,0,8,10,0,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209572
  decide +kernel

theorem step301742 : Forces 13 101 13 [1,0,3,0,8,0,10,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301743 : Forces 13 101 13 [1,12,3,0,8,0,10,7,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x14948d18c5122106)] ?_
  decide +kernel

theorem step301744 : Forces 13 101 13 [1,0,3,12,8,0,10,7,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314318818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step376421 : Forces 13 101 14 [1,0,3,0,8,12,10,7,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376422 : Forces 13 101 14 [1,13,3,0,8,12,10,7,0,5,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step376423 : Forces 13 101 14 [1,0,3,13,8,12,10,7,0,5,4,2] [] Required := by
  refine priced 10000 [(833,p 0x3262502927162882),(834,p 0x29290e1882)] ?_
  decide +kernel

theorem step376424 : Forces 13 101 14 [1,0,3,0,8,12,10,7,13,5,4,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step301745 : Forces 13 101 13 [1,0,3,0,8,12,10,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step376421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376422⟩, True.intro⟩, step376423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301746 : Forces 13 101 13 [1,0,3,0,8,0,10,7,12,5,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step209573 : Forces 13 101 12 [1,0,3,0,8,0,10,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step301742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301743⟩, True.intro⟩, step301744⟩, True.intro⟩, step301745⟩, True.intro⟩, True.intro⟩, step301746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133648 : Forces 13 101 11 [1,0,3,0,8,0,10,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209573
  decide +kernel

theorem step133649 : Forces 13 101 11 [1,0,3,0,8,0,0,7,10,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step74039 : Forces 13 101 10 [1,0,3,0,8,0,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step133644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133645⟩, True.intro⟩, step133646⟩, True.intro⟩, step133647⟩, step133648⟩, True.intro⟩, step133649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34693 : Forces 13 101 9 [1,0,3,0,8,0,0,7,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step74039
  decide +kernel

theorem step34694 : Forces 13 101 9 [1,0,3,0,0,8,0,7,0,5,4,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step133650 : Forces 13 101 11 [1,0,3,0,0,0,8,7,0,5,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step133651 : Forces 13 101 11 [1,10,3,0,0,0,8,7,0,5,4,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step133652 : Forces 13 101 11 [1,0,3,10,0,0,8,7,0,5,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98940a49c8a2314818a3122082),(2,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step301747 : Forces 13 101 13 [1,0,3,0,10,0,8,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step301748 : Forces 13 101 13 [1,12,3,0,10,0,8,7,0,5,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step301749 : Forces 13 101 13 [1,0,3,12,10,0,8,7,0,5,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step376425 : Forces 13 101 14 [1,0,3,0,10,12,8,7,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376426 : Forces 13 101 14 [1,13,3,0,10,12,8,7,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step417898 : Forces 13 101 15 [1,0,3,13,10,12,8,7,0,5,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step417899 : Forces 13 101 15 [1,14,3,13,10,12,8,7,0,5,4,2] [] Required := by
  refine collision 0 2 6 8 15 ?_
  decide +kernel

theorem step417900 : Forces 13 101 15 [1,0,3,13,10,12,8,7,14,5,4,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step376427 : Forces 13 101 14 [1,0,3,13,10,12,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step417898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step417899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376428 : Forces 13 101 14 [1,0,3,0,10,12,8,7,13,5,4,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step301750 : Forces 13 101 13 [1,0,3,0,10,12,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step376425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376426⟩, True.intro⟩, step376427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301751 : Forces 13 101 13 [1,0,3,0,10,0,8,7,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step209574 : Forces 13 101 12 [1,0,3,0,10,0,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step301747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301748⟩, True.intro⟩, step301749⟩, True.intro⟩, step301750⟩, True.intro⟩, True.intro⟩, step301751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133653 : Forces 13 101 11 [1,0,3,0,10,0,8,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209574
  decide +kernel

theorem step301752 : Forces 13 101 13 [1,0,3,0,0,10,8,7,0,5,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step301753 : Forces 13 101 13 [1,12,3,0,0,10,8,7,0,5,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step301754 : Forces 13 101 13 [1,0,3,12,0,10,8,7,0,5,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step376429 : Forces 13 101 14 [1,0,3,0,12,10,8,7,0,5,4,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step376430 : Forces 13 101 14 [1,13,3,0,12,10,8,7,0,5,4,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step376431 : Forces 13 101 14 [1,0,3,13,12,10,8,7,0,5,4,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step376432 : Forces 13 101 14 [1,0,3,0,12,10,8,7,13,5,4,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step301755 : Forces 13 101 13 [1,0,3,0,12,10,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step376429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step376430⟩, True.intro⟩, step376431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301756 : Forces 13 101 13 [1,0,3,0,0,10,8,7,12,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step209575 : Forces 13 101 12 [1,0,3,0,0,10,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step301752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301753⟩, True.intro⟩, step301754⟩, step301755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133654 : Forces 13 101 11 [1,0,3,0,0,10,8,7,0,5,4,2] [] Required := by
  refine advance 9 12 ?_ step209575
  decide +kernel

theorem step133655 : Forces 13 101 11 [1,0,3,0,0,0,8,7,10,5,4,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step74040 : Forces 13 101 10 [1,0,3,0,0,0,8,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step133650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133651⟩, True.intro⟩, step133652⟩, step133653⟩, step133654⟩, True.intro⟩, True.intro⟩, step133655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34695 : Forces 13 101 9 [1,0,3,0,0,0,8,7,0,5,4,2] [] Required := by
  refine advance 9 11 ?_ step74040
  decide +kernel

theorem step34696 : Forces 13 101 9 [1,0,3,0,0,0,0,7,8,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step15466 : Forces 13 101 8 [1,0,3,0,0,0,0,7,0,5,4,2] [] Required := by
  refine splitGap ?_ step34690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34691⟩, True.intro⟩, step34692⟩, step34693⟩, step34694⟩, step34695⟩, True.intro⟩, step34696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15467 : Forces 13 101 8 [1,0,3,0,0,0,0,0,7,5,4,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step7113 : Forces 13 101 7 [1,0,3,0,0,0,0,0,0,5,4,2] [] Required := by
  refine splitGap ?_ step15460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15461⟩, True.intro⟩, step15462⟩, step15463⟩, step15464⟩, step15465⟩, step15466⟩, step15467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2859 : Forces 13 101 6 [1,0,3,0,0,0,0,0,0,5,4,2] [] Required := by
  refine advance 10 12 ?_ step7113
  decide +kernel

theorem step919 : Forces 13 101 5 [1,0,0,3,0,0,0,0,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6596594d34472905962882),(1,p 0x6596534d13c62904922082),(1,p 0x6594d344f34529038e1882)] ?_
  decide +kernel

theorem step7114 : Forces 13 101 7 [1,4,0,3,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step7115 : Forces 13 101 7 [1,4,6,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x196596554d118a40c51862882942),(171,p 0x196596534d118a40c51862882942),(251,p 0x1965955344f14a40a51852882942),(164,p 0xcb2ca69a278a520528c2944),(178,p 0x32caa9a689e2948),(105,p 0x32caa9a289a2948),(171,p 0xcb2aa68a2314a),(181,p 0xcb2aa689e314a),(101,p 0xcb29a689e314a),(4,p 0xcb29a289e314a),(177,p 0xcae9a289e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step7116 : Forces 13 101 7 [1,4,0,3,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(179,p 0x196596554c8314418834518828c2),(178,p 0x19659653448314398834518828c2),(357,p 0x196595d344831439882c518828c2),(357,p 0x1965955344731439882c518828c2),(1072,p 0x32aa689e318c),(178,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step15468 : Forces 13 101 8 [1,4,0,3,0,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step15469 : Forces 13 101 8 [1,4,7,3,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 5001 [(278,p 0xcb2caaa94730f18a40c51852882942),(833,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step15470 : Forces 13 101 8 [1,4,0,3,7,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

end Pure13L101
