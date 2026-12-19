import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18775 : Forces 13 101 8 [1,0,0,0,0,4,0,5,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step18776 : Forces 13 101 8 [1,7,0,0,0,4,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step147036 : Forces 13 101 11 [1,0,7,0,0,4,0,5,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step147037 : Forces 13 101 11 [1,10,7,0,0,4,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step318455 : Forces 13 101 13 [1,0,7,10,0,4,0,5,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step424230 : Forces 13 101 15 [1,12,7,10,0,4,0,5,0,3,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step424231 : Forces 13 101 15 [1,12,7,10,14,4,0,5,0,3,6,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step424232 : Forces 13 101 15 [1,12,7,10,0,4,14,5,0,3,6,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step424233 : Forces 13 101 15 [1,12,7,10,0,4,0,5,14,3,6,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step387458 : Forces 13 101 14 [1,12,7,10,0,4,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step424230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424231⟩, True.intro⟩, step424232⟩, True.intro⟩, step424233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318456 : Forces 13 101 13 [1,12,7,10,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step387458
  decide +kernel

theorem step318457 : Forces 13 101 13 [1,0,7,10,12,4,0,5,0,3,6,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step318458 : Forces 13 101 13 [1,0,7,10,0,4,12,5,0,3,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step318459 : Forces 13 101 13 [1,0,7,10,0,4,0,5,12,3,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step225230 : Forces 13 101 12 [1,0,7,10,0,4,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step318455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318456⟩, True.intro⟩, True.intro⟩, step318457⟩, True.intro⟩, step318458⟩, True.intro⟩, step318459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147038 : Forces 13 101 11 [1,0,7,10,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step225230
  decide +kernel

theorem step147039 : Forces 13 101 11 [1,0,7,0,10,4,0,5,0,3,6,2] [] Required := by
  refine priced 9999 [(476,p 0xc98941320e610728d1883122082),(714,p 0xc98941120e610728d1883122082),(477,p 0x2239cc10840a1082),(952,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step147040 : Forces 13 101 11 [1,0,7,0,0,4,10,5,0,3,6,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940b49c524c44f1883122082),(864,p 0xb10840a1082)] ?_
  decide +kernel

theorem step147041 : Forces 13 101 11 [1,0,7,0,0,4,0,5,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step85766 : Forces 13 101 10 [1,0,7,0,0,4,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step147036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147037⟩, True.intro⟩, step147038⟩, step147039⟩, True.intro⟩, step147040⟩, True.intro⟩, step147041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41467 : Forces 13 101 9 [1,0,7,0,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85766
  decide +kernel

theorem step18777 : Forces 13 101 8 [1,0,7,0,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41467
  decide +kernel

theorem step147042 : Forces 13 101 11 [1,0,0,7,0,4,0,5,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step147043 : Forces 13 101 11 [1,10,0,7,0,4,0,5,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step318460 : Forces 13 101 13 [1,0,10,7,0,4,0,5,0,3,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step424234 : Forces 13 101 15 [1,12,10,7,0,4,0,5,0,3,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step424235 : Forces 13 101 15 [1,12,10,7,14,4,0,5,0,3,6,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step424236 : Forces 13 101 15 [1,12,10,7,0,4,14,5,0,3,6,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step424237 : Forces 13 101 15 [1,12,10,7,0,4,0,5,14,3,6,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step387459 : Forces 13 101 14 [1,12,10,7,0,4,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step424234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424235⟩, True.intro⟩, step424236⟩, True.intro⟩, step424237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318461 : Forces 13 101 13 [1,12,10,7,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 0 2 ?_ step387459
  decide +kernel

theorem step318462 : Forces 13 101 13 [1,0,10,7,12,4,0,5,0,3,6,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca1ce4122082)] ?_
  decide +kernel

theorem step318463 : Forces 13 101 13 [1,0,10,7,0,4,12,5,0,3,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step318464 : Forces 13 101 13 [1,0,10,7,0,4,0,5,12,3,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step225231 : Forces 13 101 12 [1,0,10,7,0,4,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step318460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318461⟩, True.intro⟩, True.intro⟩, step318462⟩, True.intro⟩, step318463⟩, True.intro⟩, step318464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147044 : Forces 13 101 11 [1,0,10,7,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 9 12 ?_ step225231
  decide +kernel

theorem step147045 : Forces 13 101 11 [1,0,0,7,10,4,0,5,0,3,6,2] [] Required := by
  refine priced 9999 [(1111,p 0xc98941120e61072873906922082),(370,p 0x2a4a5044839838a1082),(741,p 0x739c38a1082)] ?_
  decide +kernel

theorem step147046 : Forces 13 101 11 [1,0,0,7,0,4,10,5,0,3,6,2] [] Required := by
  refine priced 10004 [(870,p 0xc98940a49c4a4c4482906922082),(434,p 0x4a5234529048a1082),(1957,p 0x38a1082)] ?_
  decide +kernel

theorem step147047 : Forces 13 101 11 [1,0,0,7,0,4,0,5,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step85767 : Forces 13 101 10 [1,0,0,7,0,4,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step147042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147043⟩, step147044⟩, True.intro⟩, step147045⟩, True.intro⟩, step147046⟩, True.intro⟩, step147047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41468 : Forces 13 101 9 [1,0,0,7,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85767
  decide +kernel

theorem step18778 : Forces 13 101 8 [1,0,0,7,0,4,0,5,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41468
  decide +kernel

theorem step18779 : Forces 13 101 8 [1,0,0,0,7,4,0,5,0,3,6,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step18780 : Forces 13 101 8 [1,0,0,0,0,4,7,5,0,3,6,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step18781 : Forces 13 101 8 [1,0,0,0,0,4,0,5,7,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step8650 : Forces 13 101 7 [1,0,0,0,0,4,0,5,0,3,6,2] [] Required := by
  refine splitGap ?_ step18775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18776⟩, step18777⟩, step18778⟩, step18779⟩, True.intro⟩, step18780⟩, True.intro⟩, step18781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3279 : Forces 13 101 6 [1,0,0,0,0,4,0,0,5,3,0,2] [] Required := by
  refine priced 10001 [(263,p 0x19316a18b49954a39899e69a3082),(461,p 0x19316a18b49554939879a4922082),(460,p 0x19316a18b49544739879a4922082),(132,p 0x19316a18b49544739879a48e1882),(131,p 0x19316a18b4933c739879a38e1882),(132,p 0x19316a18b4933c739879238e1882)] ?_
  decide +kernel

theorem step8651 : Forces 13 101 7 [1,0,0,0,0,4,0,0,0,3,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594c939889e5962882),(1,p 0x6534c839879a4922082),(1,p 0x4d344739869638e1882)] ?_
  decide +kernel

theorem step8652 : Forces 13 101 7 [1,6,0,0,0,4,0,0,0,3,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step85768 : Forces 13 101 10 [1,0,6,0,0,4,0,0,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step85769 : Forces 13 101 10 [1,9,6,0,0,4,0,0,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step85770 : Forces 13 101 10 [1,0,6,9,0,4,0,0,0,3,5,2] [] Required := by
  refine priced 6 [(1,p 0x1955120e61e314814a3122082)] ?_
  decide +kernel

theorem step85771 : Forces 13 101 10 [1,0,6,0,9,4,0,0,0,3,5,2] [] Required := by
  refine priced 40 [(1,p 0x1955120e60e728d1883122082),(5,p 0x1955120e60e728d14830e1882),(2,p 0xaa278e730910830e1882),(3,p 0x89e39cc10840a1082)] ?_
  decide +kernel

theorem step85772 : Forces 13 101 10 [1,0,6,0,0,4,9,0,0,3,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1954841c420c3cd1483122082),(1538,p 0x194c841c420c3cb10830e1882),(769,p 0x421034910830a1082),(1154,p 0x84202108)] ?_
  decide +kernel

theorem step225232 : Forces 13 101 12 [1,0,6,0,0,4,0,9,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step225233 : Forces 13 101 12 [1,11,6,0,0,4,0,9,0,3,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xc94941120e61e68841842082102),(1428,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step225234 : Forces 13 101 12 [1,0,6,11,0,4,0,9,0,3,5,2] [] Required := by
  refine priced 10000 [(937,p 0xc98941120e61e314818a3122082),(313,p 0xc94941120e61e314818a3122082),(625,p 0x25292239cc18a50e1882)] ?_
  decide +kernel

theorem step225235 : Forces 13 101 12 [1,0,6,0,11,4,0,9,0,3,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98941120e610728d1883122082),(1,p 0xa4a488e730910830e1882)] ?_
  decide +kernel

theorem step318465 : Forces 13 101 13 [1,0,6,0,0,4,11,9,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step318466 : Forces 13 101 13 [1,12,6,0,0,4,11,9,0,3,5,2] [] Required := by
  refine priced 2 [(1,p 0xa4a46922106)] ?_
  decide +kernel

theorem step387460 : Forces 13 101 14 [1,0,6,12,0,4,11,9,0,3,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387461 : Forces 13 101 14 [1,13,6,12,0,4,11,9,0,3,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step424238 : Forces 13 101 15 [1,0,6,12,13,4,11,9,0,3,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424239 : Forces 13 101 15 [1,14,6,12,13,4,11,9,0,3,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step424240 : Forces 13 101 15 [1,0,6,12,13,4,11,9,14,3,5,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step387462 : Forces 13 101 14 [1,0,6,12,13,4,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step424238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387463 : Forces 13 101 14 [1,0,6,12,0,4,11,9,13,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step318467 : Forces 13 101 13 [1,0,6,12,0,4,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step387460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387461⟩, True.intro⟩, True.intro⟩, step387462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318468 : Forces 13 101 13 [1,0,6,0,12,4,11,9,0,3,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94940d14830e1882),(1666,p 0x10840a1082)] ?_
  decide +kernel

theorem step318469 : Forces 13 101 13 [1,0,6,0,0,4,11,9,12,3,5,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step225236 : Forces 13 101 12 [1,0,6,0,0,4,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step318465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318466⟩, True.intro⟩, step318467⟩, step318468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225237 : Forces 13 101 12 [1,0,6,0,0,4,0,9,11,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step147048 : Forces 13 101 11 [1,0,6,0,0,4,0,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step225232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225233⟩, True.intro⟩, step225234⟩, step225235⟩, True.intro⟩, step225236⟩, True.intro⟩, step225237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85773 : Forces 13 101 10 [1,0,6,0,0,4,0,9,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step147048
  decide +kernel

theorem step85774 : Forces 13 101 10 [1,0,6,0,0,4,0,0,9,3,5,2] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step41469 : Forces 13 101 9 [1,0,6,0,0,4,0,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step85768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85769⟩, True.intro⟩, step85770⟩, step85771⟩, True.intro⟩, step85772⟩, step85773⟩, step85774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18782 : Forces 13 101 8 [1,0,6,0,0,4,0,0,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41469
  decide +kernel

theorem step8653 : Forces 13 101 7 [1,0,6,0,0,4,0,0,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18782
  decide +kernel

theorem step85775 : Forces 13 101 10 [1,0,0,6,0,4,0,0,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step85776 : Forces 13 101 10 [1,9,0,6,0,4,0,0,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step85777 : Forces 13 101 10 [1,0,9,6,0,4,0,0,0,3,5,2] [] Required := by
  refine priced 10003 [(303,p 0x1965120e61e394818a3122082),(455,p 0x1955120e61e394818a3122082),(303,p 0x1955120e61a314814a3122082),(606,p 0xca6890730d18a4122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step85778 : Forces 13 101 10 [1,0,0,6,9,4,0,0,0,3,5,2] [] Required := by
  refine priced 8 [(1,p 0x1965120e60e72873905922082),(1,p 0x113c739838a1082)] ?_
  decide +kernel

theorem step85779 : Forces 13 101 10 [1,0,0,6,0,4,9,0,0,3,5,2] [] Required := by
  refine priced 20 [(1,p 0x1964941c420c4472906922082),(1,p 0x1954841c420c3c62904922082),(1,p 0x194c841c420c3c629048e1882),(1,p 0x10840529438a1082),(1,p 0x842038a1082)] ?_
  decide +kernel

theorem step225238 : Forces 13 101 12 [1,0,0,6,0,4,0,9,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step387464 : Forces 13 101 14 [1,11,0,6,0,4,0,9,0,3,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step387465 : Forces 13 101 14 [1,11,13,6,0,4,0,9,0,3,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e3148),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step387466 : Forces 13 101 14 [1,11,0,6,13,4,0,9,0,3,5,2] [] Required := by
  refine priced 8 [(1,p 0x32625044839839ca2c418820c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step424241 : Forces 13 101 15 [1,11,0,6,0,4,13,9,0,3,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424242 : Forces 13 101 15 [1,11,14,6,0,4,13,9,0,3,5,2] [] Required := by
  refine collision 0 3 5 8 26 ?_
  decide +kernel

theorem step441309 : Forces 13 101 16 [1,11,0,6,14,4,13,9,0,3,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441310 : Forces 13 101 16 [1,11,15,6,14,4,13,9,0,3,5,2] [] Required := by
  refine collision 1 3 5 8 26 ?_
  decide +kernel

theorem step441311 : Forces 13 101 16 [1,11,0,6,14,4,13,9,15,3,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step424243 : Forces 13 101 15 [1,11,0,6,14,4,13,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step441309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424244 : Forces 13 101 15 [1,11,0,6,0,4,13,9,14,3,5,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step387467 : Forces 13 101 14 [1,11,0,6,0,4,13,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step424241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424242⟩, True.intro⟩, step424243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387468 : Forces 13 101 14 [1,11,0,6,0,4,0,9,13,3,5,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step318470 : Forces 13 101 13 [1,11,0,6,0,4,0,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step387464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387465⟩, True.intro⟩, step387466⟩, True.intro⟩, step387467⟩, True.intro⟩, step387468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225239 : Forces 13 101 12 [1,11,0,6,0,4,0,9,0,3,5,2] [] Required := by
  refine advance 0 2 ?_ step318470
  decide +kernel

theorem step225240 : Forces 13 101 12 [1,0,11,6,0,4,0,9,0,3,5,2] [] Required := by
  refine priced 6 [(1,p 0xc94941120e61e314814a3122082)] ?_
  decide +kernel

theorem step225241 : Forces 13 101 12 [1,0,0,6,11,4,0,9,0,3,5,2] [] Required := by
  refine priced 9999 [(294,p 0xc98941120e60e72873906922082),(294,p 0xc98941120e60e72873905922082),(294,p 0xc94941120e60e72873905922082),(1177,p 0x525244739848a1082),(1176,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step318471 : Forces 13 101 13 [1,0,0,6,0,4,11,9,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step318472 : Forces 13 101 13 [1,12,0,6,0,4,11,9,0,3,5,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0524e252622394834418820c2),(2,p 0x529418c6),(1,p 0x18c6)] ?_
  decide +kernel

theorem step387469 : Forces 13 101 14 [1,0,12,6,0,4,11,9,0,3,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step448251 : Forces 13 101 17 [1,13,12,6,0,4,11,9,0,3,5,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step448252 : Forces 13 101 17 [1,13,12,6,16,4,11,9,0,3,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step448253 : Forces 13 101 17 [1,13,12,6,0,4,11,9,16,3,5,2] [] Required := by
  refine collision 0 3 8 12 26 ?_
  decide +kernel

theorem step441312 : Forces 13 101 16 [1,13,12,6,0,4,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step448251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424245 : Forces 13 101 15 [1,13,12,6,0,4,11,9,0,3,5,2] [] Required := by
  refine advance 5 7 ?_ step441312
  decide +kernel

theorem step387470 : Forces 13 101 14 [1,13,12,6,0,4,11,9,0,3,5,2] [] Required := by
  refine advance 0 2 ?_ step424245
  decide +kernel

theorem step387471 : Forces 13 101 14 [1,0,12,6,13,4,11,9,0,3,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262502527122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step387472 : Forces 13 101 14 [1,0,12,6,0,4,11,9,13,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step318473 : Forces 13 101 13 [1,0,12,6,0,4,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step387469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387470⟩, True.intro⟩, True.intro⟩, step387471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318474 : Forces 13 101 13 [1,0,0,6,12,4,11,9,0,3,5,2] [] Required := by
  refine priced 2 [(1,p 0xa4a448a1082)] ?_
  decide +kernel

theorem step318475 : Forces 13 101 13 [1,0,0,6,0,4,11,9,12,3,5,2] [] Required := by
  refine collision 6 8 8 11 20 ?_
  decide +kernel

theorem step225242 : Forces 13 101 12 [1,0,0,6,0,4,11,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step318471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318472⟩, step318473⟩, True.intro⟩, step318474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225243 : Forces 13 101 12 [1,0,0,6,0,4,0,9,11,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step147049 : Forces 13 101 11 [1,0,0,6,0,4,0,9,0,3,5,2] [] Required := by
  refine splitGap ?_ step225238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225239⟩, step225240⟩, True.intro⟩, step225241⟩, True.intro⟩, step225242⟩, True.intro⟩, step225243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85780 : Forces 13 101 10 [1,0,0,6,0,4,0,9,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step147049
  decide +kernel

theorem step85781 : Forces 13 101 10 [1,0,0,6,0,4,0,0,9,3,5,2] [] Required := by
  refine priced 10000 [(789,p 0xcaa41cc3c72906922082),(527,p 0x9a641cc3c62904922082),(263,p 0x89e39cc34629048a1082)] ?_
  decide +kernel

theorem step41470 : Forces 13 101 9 [1,0,0,6,0,4,0,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step85775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85776⟩, step85777⟩, True.intro⟩, step85778⟩, True.intro⟩, step85779⟩, step85780⟩, step85781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18783 : Forces 13 101 8 [1,0,0,6,0,4,0,0,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41470
  decide +kernel

theorem step8654 : Forces 13 101 7 [1,0,0,6,0,4,0,0,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18783
  decide +kernel

theorem step8655 : Forces 13 101 7 [1,0,0,0,6,4,0,0,0,3,5,2] [] Required := by
  refine collision 4 6 9 12 10 ?_
  decide +kernel

theorem step8656 : Forces 13 101 7 [1,0,0,0,0,4,6,0,0,3,5,2] [] Required := by
  refine collision 5 7 9 12 10 ?_
  decide +kernel

theorem step85782 : Forces 13 101 10 [1,0,0,0,0,4,0,6,0,3,5,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step85783 : Forces 13 101 10 [1,9,0,0,0,4,0,6,0,3,5,2] [] Required := by
  refine collision 0 2 9 12 10 ?_
  decide +kernel

theorem step225244 : Forces 13 101 12 [1,0,9,0,0,4,0,6,0,3,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step225245 : Forces 13 101 12 [1,11,9,0,0,4,0,6,0,3,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98941320e62268a41842082102),(2,p 0x1ce7162108)] ?_
  decide +kernel

theorem step318476 : Forces 13 101 13 [1,0,9,11,0,4,0,6,0,3,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step318477 : Forces 13 101 13 [1,12,9,11,0,4,0,6,0,3,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step318478 : Forces 13 101 13 [1,0,9,11,12,4,0,6,0,3,5,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step387473 : Forces 13 101 14 [1,0,9,11,0,4,12,6,0,3,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387474 : Forces 13 101 14 [1,13,9,11,0,4,12,6,0,3,5,2] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step387475 : Forces 13 101 14 [1,0,9,11,13,4,12,6,0,3,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262502527122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step387476 : Forces 13 101 14 [1,0,9,11,0,4,12,6,13,3,5,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step318479 : Forces 13 101 13 [1,0,9,11,0,4,12,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step387473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387474⟩, True.intro⟩, True.intro⟩, step387475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318480 : Forces 13 101 13 [1,0,9,11,0,4,0,6,12,3,5,2] [] Required := by
  refine collision 2 4 8 11 20 ?_
  decide +kernel

theorem step225246 : Forces 13 101 12 [1,0,9,11,0,4,0,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step318476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318477⟩, True.intro⟩, True.intro⟩, step318478⟩, True.intro⟩, step318479⟩, True.intro⟩, step318480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225247 : Forces 13 101 12 [1,0,9,0,11,4,0,6,0,3,5,2] [] Required := by
  refine priced 10002 [(714,p 0xc98941120e610728d1883122082),(715,p 0xc94941120e60e728d10830e1882),(714,p 0x1e39cc10840a1082),(714,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step225248 : Forces 13 101 12 [1,0,9,0,0,4,11,6,0,3,5,2] [] Required := by
  refine priced 5000 [(357,p 0xc98940a49c4a4c44f1883122082),(536,p 0x525234910830e1882),(357,p 0xd10840a1082)] ?_
  decide +kernel

theorem step225249 : Forces 13 101 12 [1,0,9,0,0,4,0,6,11,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step147050 : Forces 13 101 11 [1,0,9,0,0,4,0,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step225244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225245⟩, True.intro⟩, step225246⟩, step225247⟩, True.intro⟩, step225248⟩, True.intro⟩, step225249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85784 : Forces 13 101 10 [1,0,9,0,0,4,0,6,0,3,5,2] [] Required := by
  refine advance 9 12 ?_ step147050
  decide +kernel

theorem step85785 : Forces 13 101 10 [1,0,0,9,0,4,0,6,0,3,5,2] [] Required := by
  refine priced 10003 [(521,p 0x1931282a49cc4472906922082),(104,p 0x1931282641cc4472906922082),(417,p 0x1931282241cc3c62905922082),(1875,p 0xe738529438a1082)] ?_
  decide +kernel

theorem step85786 : Forces 13 101 10 [1,0,0,0,9,4,0,6,0,3,5,2] [] Required := by
  refine priced 10000 [(69,p 0x1931283261cc28e52279a3082),(695,p 0x1931282641cc20e51a6922082),(417,p 0x1929282241cc1ce51a48e1882),(1736,p 0x1ce71238a1082)] ?_
  decide +kernel

theorem step85787 : Forces 13 101 10 [1,0,0,0,0,4,9,6,0,3,5,2] [] Required := by
  refine priced 16 [(1,p 0x19312818938b4988a26922082),(1,p 0x94a469238a1082),(4,p 0x59238a1082)] ?_
  decide +kernel

theorem step85788 : Forces 13 101 10 [1,0,0,0,0,4,0,6,9,3,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step41471 : Forces 13 101 9 [1,0,0,0,0,4,0,6,0,3,5,2] [] Required := by
  refine splitGap ?_ step85782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step85783⟩, step85784⟩, step85785⟩, step85786⟩, True.intro⟩, step85787⟩, True.intro⟩, step85788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18784 : Forces 13 101 8 [1,0,0,0,0,4,0,6,0,3,5,2] [] Required := by
  refine advance 9 11 ?_ step41471
  decide +kernel

theorem step8657 : Forces 13 101 7 [1,0,0,0,0,4,0,6,0,3,5,2] [] Required := by
  refine advance 10 12 ?_ step18784
  decide +kernel

theorem step8658 : Forces 13 101 7 [1,0,0,0,0,4,0,0,6,3,5,2] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step3280 : Forces 13 101 6 [1,0,0,0,0,4,0,0,0,3,5,2] [] Required := by
  refine splitGap ?_ step8651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8652⟩, step8653⟩, step8654⟩, step8655⟩, True.intro⟩, step8656⟩, step8657⟩, step8658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3281 : Forces 13 101 6 [1,0,0,0,0,0,4,0,0,3,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d465925072689e5962882),(1,p 0x3262d465325072279a4922082),(1,p 0x3262d44d321071e69638e1882)] ?_
  decide +kernel

theorem step18785 : Forces 13 101 8 [1,5,0,0,0,0,4,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step41472 : Forces 13 101 9 [1,5,7,0,0,0,4,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step41473 : Forces 13 101 9 [1,5,7,8,0,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step85789 : Forces 13 101 10 [1,5,7,0,8,0,4,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step85790 : Forces 13 101 10 [1,5,7,9,8,0,4,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d072a498a20c41061863083182),(104,p 0x3262d46592d072a498a1cc40e61863083182),(48,p 0x3262d46592d072a418a1cc40e61863083182),(19,p 0xc98b51964b41c89062873103986),(200,p 0xc98b51964b41c89062863103186),(200,p 0xc98b51964a41c89062863103186),(19,p 0xc98b5195ca41c89062863103186),(19,p 0x64c5a8cae420e4473143188),(57,p 0x3262d4657210722398a),(38,p 0x3262d4655210722398a),(19,p 0x3262d4555210722318a),(915,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step85791 : Forces 13 101 10 [1,5,7,0,8,9,4,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step85792 : Forces 13 101 10 [1,5,7,0,8,0,4,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step85793 : Forces 13 101 10 [1,5,7,0,8,0,4,0,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85794 : Forces 13 101 10 [1,5,7,0,8,0,4,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step41474 : Forces 13 101 9 [1,5,7,0,8,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85790⟩, True.intro⟩, step85791⟩, True.intro⟩, step85792⟩, step85793⟩, True.intro⟩, step85794⟩, True.intro⟩
  decide +kernel

theorem step41475 : Forces 13 101 9 [1,5,7,0,0,8,4,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step41476 : Forces 13 101 9 [1,5,7,0,0,0,4,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step41477 : Forces 13 101 9 [1,5,7,0,0,0,4,0,8,3,0,2] [] Required := by
  refine priced 10002 [(1364,p 0x64c5a862d254a41c89e68a41842082102),(454,p 0xc98b50842079a2108),(227,p 0x1e294a)] ?_
  decide +kernel

theorem step41478 : Forces 13 101 9 [1,5,7,0,0,0,4,0,0,3,8,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step18786 : Forces 13 101 8 [1,5,7,0,0,0,4,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41473⟩, step41474⟩, step41475⟩, True.intro⟩, step41476⟩, step41477⟩, True.intro⟩, step41478⟩, True.intro⟩
  decide +kernel

end Pure13L101
