import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19236 : Forces 13 101 8 [1,0,0,0,0,4,0,0,0,6,3,2] [7] Required := by
  refine priced 18 [(1,p 0x6594c939889e5962882),(1,p 0x6534c839879a4922082),(1,p 0x4d344739869638e1882)] ?_
  decide +kernel

theorem step19237 : Forces 13 101 8 [1,7,0,0,0,4,0,0,0,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x32ca241cc3cd2c418820c2),(2,p 0x4d13c739869218c6),(1,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step42764 : Forces 13 101 9 [1,0,7,0,0,4,0,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step42765 : Forces 13 101 9 [1,8,7,0,0,4,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42766 : Forces 13 101 9 [1,0,7,8,0,4,0,0,0,6,3,2] [] Required := by
  refine priced 10003 [(625,p 0x1965120e61e314818a3122082),(938,p 0x194d120e61e314814a3122082),(312,p 0x1344f1ce60a1082),(1563,p 0x2239ce)] ?_
  decide +kernel

theorem step42767 : Forces 13 101 9 [1,0,7,0,8,4,0,0,0,6,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e60e728d14830e1882),(1666,p 0x9a239ce10840a1082)] ?_
  decide +kernel

theorem step42768 : Forces 13 101 9 [1,0,7,0,0,4,8,0,0,6,3,2] [] Required := by
  refine priced 10001 [(833,p 0x194c841c420c3cd10830e1882),(834,p 0x194c841c420c3cb10830e1882),(833,p 0x9a2420e34910830a1082),(833,p 0x2642102c910830a1082),(834,p 0x84202108)] ?_
  decide +kernel

theorem step151071 : Forces 13 101 11 [1,0,7,0,0,4,0,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step151072 : Forces 13 101 11 [1,10,7,0,0,4,0,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step324986 : Forces 13 101 13 [1,0,7,10,0,4,0,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step426860 : Forces 13 101 15 [1,12,7,10,0,4,0,8,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426861 : Forces 13 101 15 [1,12,7,10,14,4,0,8,0,6,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x32525044839839ca),(1428,p 0x25291e39cc)] ?_
  decide +kernel

theorem step442440 : Forces 13 101 16 [1,12,7,10,0,4,14,8,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442441 : Forces 13 101 16 [1,12,7,10,15,4,14,8,0,6,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step442442 : Forces 13 101 16 [1,12,7,10,0,4,14,8,15,6,3,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step426862 : Forces 13 101 15 [1,12,7,10,0,4,14,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step442440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426863 : Forces 13 101 15 [1,12,7,10,0,4,0,8,14,6,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step391663 : Forces 13 101 14 [1,12,7,10,0,4,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step426860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426861⟩, True.intro⟩, step426862⟩, True.intro⟩, step426863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324987 : Forces 13 101 13 [1,12,7,10,0,4,0,8,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step391663
  decide +kernel

theorem step324988 : Forces 13 101 13 [1,0,7,10,12,4,0,8,0,6,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc1ce5122082)] ?_
  decide +kernel

theorem step391664 : Forces 13 101 14 [1,0,7,10,0,4,12,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step391665 : Forces 13 101 14 [1,13,7,10,0,4,12,8,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step391666 : Forces 13 101 14 [1,0,7,10,13,4,12,8,0,6,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step391667 : Forces 13 101 14 [1,0,7,10,0,4,12,8,13,6,3,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step324989 : Forces 13 101 13 [1,0,7,10,0,4,12,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step391664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391665⟩, True.intro⟩, True.intro⟩, step391666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324990 : Forces 13 101 13 [1,0,7,10,0,4,0,8,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step230737 : Forces 13 101 12 [1,0,7,10,0,4,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step324986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324987⟩, True.intro⟩, True.intro⟩, step324988⟩, True.intro⟩, step324989⟩, True.intro⟩, step324990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151073 : Forces 13 101 11 [1,0,7,10,0,4,0,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230737
  decide +kernel

theorem step324991 : Forces 13 101 13 [1,0,7,0,10,4,0,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step324992 : Forces 13 101 13 [1,12,7,0,10,4,0,8,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step324993 : Forces 13 101 13 [1,0,7,12,10,4,0,8,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step391668 : Forces 13 101 14 [1,0,7,0,10,4,12,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step391669 : Forces 13 101 14 [1,13,7,0,10,4,12,8,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step391670 : Forces 13 101 14 [1,0,7,13,10,4,12,8,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step391671 : Forces 13 101 14 [1,0,7,0,10,4,12,8,13,6,3,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step324994 : Forces 13 101 13 [1,0,7,0,10,4,12,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step391668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391669⟩, True.intro⟩, step391670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324995 : Forces 13 101 13 [1,0,7,0,10,4,0,8,12,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d14830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step230738 : Forces 13 101 12 [1,0,7,0,10,4,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step324991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324992⟩, True.intro⟩, step324993⟩, True.intro⟩, True.intro⟩, step324994⟩, True.intro⟩, step324995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151074 : Forces 13 101 11 [1,0,7,0,10,4,0,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230738
  decide +kernel

theorem step324996 : Forces 13 101 13 [1,0,7,0,0,4,10,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step324997 : Forces 13 101 13 [1,12,7,0,0,4,10,8,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0xa4a46922106)] ?_
  decide +kernel

theorem step391672 : Forces 13 101 14 [1,0,7,12,0,4,10,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step391673 : Forces 13 101 14 [1,13,7,12,0,4,10,8,0,6,3,2] [] Required := by
  refine collision 0 2 5 7 14 ?_
  decide +kernel

theorem step391674 : Forces 13 101 14 [1,0,7,12,13,4,10,8,0,6,3,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a04a4e2526122082),(2857,p 0x25290a1082)] ?_
  decide +kernel

theorem step391675 : Forces 13 101 14 [1,0,7,12,0,4,10,8,13,6,3,2] [] Required := by
  refine collision 5 8 8 11 22 ?_
  decide +kernel

theorem step324998 : Forces 13 101 13 [1,0,7,12,0,4,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step391672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391673⟩, True.intro⟩, True.intro⟩, step391674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324999 : Forces 13 101 13 [1,0,7,0,12,4,10,8,0,6,3,2] [] Required := by
  refine priced 16 [(1,p 0x326250292712930f1883122082),(5,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step325000 : Forces 13 101 13 [1,0,7,0,0,4,10,8,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step230739 : Forces 13 101 12 [1,0,7,0,0,4,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step324996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324997⟩, True.intro⟩, step324998⟩, step324999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151075 : Forces 13 101 11 [1,0,7,0,0,4,10,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230739
  decide +kernel

theorem step151076 : Forces 13 101 11 [1,0,7,0,0,4,0,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step88712 : Forces 13 101 10 [1,0,7,0,0,4,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step151071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151072⟩, True.intro⟩, step151073⟩, step151074⟩, True.intro⟩, step151075⟩, True.intro⟩, step151076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42769 : Forces 13 101 9 [1,0,7,0,0,4,0,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88712
  decide +kernel

theorem step42770 : Forces 13 101 9 [1,0,7,0,0,4,0,0,8,6,3,2] [] Required := by
  refine priced 10001 [(345,p 0xcaa49cc44f1c83122082),(172,p 0xaa641cc3cd1483122082),(173,p 0xaa241cc3cd10830e1882),(1207,p 0xa9e39cc34b10830e1882),(344,p 0x99e39cc34b10830e1882)] ?_
  decide +kernel

theorem step19238 : Forces 13 101 8 [1,0,7,0,0,4,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42765⟩, True.intro⟩, step42766⟩, step42767⟩, True.intro⟩, step42768⟩, step42769⟩, step42770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42771 : Forces 13 101 9 [1,0,0,7,0,4,0,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step42772 : Forces 13 101 9 [1,8,0,7,0,4,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42773 : Forces 13 101 9 [1,0,8,7,0,4,0,0,0,6,3,2] [] Required := by
  refine priced 10003 [(625,p 0x1965120e61e314818a3122082),(938,p 0x194d120e61e314814a3122082),(312,p 0x1344f1ce60a1082),(1563,p 0x2239ce)] ?_
  decide +kernel

theorem step42774 : Forces 13 101 9 [1,0,0,7,8,4,0,0,0,6,3,2] [] Required := by
  refine priced 16 [(2,p 0xca688e730739448a1082),(1,p 0x4d144739848a1082),(5,p 0x1344739c48a1082)] ?_
  decide +kernel

theorem step42775 : Forces 13 101 9 [1,0,0,7,0,4,8,0,0,6,3,2] [] Required := by
  refine priced 10002 [(278,p 0x1964a41c4a0c4472906922082),(1111,p 0x194c841c420c3c629048e1882),(555,p 0x26890838629448a1082),(834,p 0x990840529448a1082),(555,p 0x842038a1082)] ?_
  decide +kernel

theorem step151077 : Forces 13 101 11 [1,0,0,7,0,4,0,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step151078 : Forces 13 101 11 [1,10,0,7,0,4,0,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step325001 : Forces 13 101 13 [1,0,10,7,0,4,0,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step426864 : Forces 13 101 15 [1,12,10,7,0,4,0,8,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426865 : Forces 13 101 15 [1,12,10,7,14,4,0,8,0,6,3,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step426866 : Forces 13 101 15 [1,12,10,7,0,4,14,8,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step426867 : Forces 13 101 15 [1,12,10,7,0,4,0,8,14,6,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step391676 : Forces 13 101 14 [1,12,10,7,0,4,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step426864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426865⟩, True.intro⟩, step426866⟩, True.intro⟩, step426867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325002 : Forces 13 101 13 [1,12,10,7,0,4,0,8,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step391676
  decide +kernel

theorem step325003 : Forces 13 101 13 [1,0,10,7,12,4,0,8,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0x325a5044839841ca1ce4122082),(769,p 0x1929282241cc1ce5122082),(385,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step391677 : Forces 13 101 14 [1,0,10,7,0,4,12,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step391678 : Forces 13 101 14 [1,13,10,7,0,4,12,8,0,6,3,2] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step391679 : Forces 13 101 14 [1,0,10,7,13,4,12,8,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step391680 : Forces 13 101 14 [1,0,10,7,0,4,12,8,13,6,3,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step325004 : Forces 13 101 13 [1,0,10,7,0,4,12,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step391677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391678⟩, True.intro⟩, True.intro⟩, step391679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325005 : Forces 13 101 13 [1,0,10,7,0,4,0,8,12,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step230740 : Forces 13 101 12 [1,0,10,7,0,4,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step325001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step325002⟩, True.intro⟩, True.intro⟩, step325003⟩, True.intro⟩, step325004⟩, True.intro⟩, step325005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151079 : Forces 13 101 11 [1,0,10,7,0,4,0,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230740
  decide +kernel

theorem step151080 : Forces 13 101 11 [1,0,0,7,10,4,0,8,0,6,3,2] [] Required := by
  refine priced 20 [(2,p 0xc98941120e61072873906922082),(1,p 0x4a5244739838a1082),(3,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step151081 : Forces 13 101 11 [1,0,0,7,0,4,10,8,0,6,3,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c4472906922082),(1818,p 0x529438a1082),(455,p 0x38a1082),(454,p 0x18c6)] ?_
  decide +kernel

theorem step151082 : Forces 13 101 11 [1,0,0,7,0,4,0,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step88713 : Forces 13 101 10 [1,0,0,7,0,4,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step151077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151078⟩, step151079⟩, True.intro⟩, step151080⟩, True.intro⟩, step151081⟩, True.intro⟩, step151082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42776 : Forces 13 101 9 [1,0,0,7,0,4,0,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88713
  decide +kernel

theorem step42777 : Forces 13 101 9 [1,0,0,7,0,4,0,0,8,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0xca649cc3c72904922082),(1250,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step19239 : Forces 13 101 8 [1,0,0,7,0,4,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42772⟩, step42773⟩, True.intro⟩, step42774⟩, True.intro⟩, step42775⟩, step42776⟩, step42777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19240 : Forces 13 101 8 [1,0,0,0,7,4,0,0,0,6,3,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step19241 : Forces 13 101 8 [1,0,0,0,0,4,7,0,0,6,3,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step42778 : Forces 13 101 9 [1,0,0,0,0,4,0,7,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step42779 : Forces 13 101 9 [1,8,0,0,0,4,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step151083 : Forces 13 101 11 [1,0,8,0,0,4,0,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step151084 : Forces 13 101 11 [1,10,8,0,0,4,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step325006 : Forces 13 101 13 [1,0,8,10,0,4,0,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step426868 : Forces 13 101 15 [1,12,8,10,0,4,0,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426869 : Forces 13 101 15 [1,12,8,10,14,4,0,7,0,6,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step426870 : Forces 13 101 15 [1,12,8,10,0,4,14,7,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step426871 : Forces 13 101 15 [1,12,8,10,0,4,0,7,14,6,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step391681 : Forces 13 101 14 [1,12,8,10,0,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step426868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426869⟩, True.intro⟩, step426870⟩, True.intro⟩, step426871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325007 : Forces 13 101 13 [1,12,8,10,0,4,0,7,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step391681
  decide +kernel

theorem step391682 : Forces 13 101 14 [1,0,8,10,12,4,0,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step391683 : Forces 13 101 14 [1,13,8,10,12,4,0,7,0,6,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step426872 : Forces 13 101 15 [1,0,8,10,12,4,13,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step426873 : Forces 13 101 15 [1,14,8,10,12,4,13,7,0,6,3,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step426874 : Forces 13 101 15 [1,0,8,10,12,4,13,7,14,6,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step391684 : Forces 13 101 14 [1,0,8,10,12,4,13,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step426872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step426873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391685 : Forces 13 101 14 [1,0,8,10,12,4,0,7,13,6,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step325008 : Forces 13 101 13 [1,0,8,10,12,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step391682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391684⟩, True.intro⟩, step391685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391686 : Forces 13 101 14 [1,0,8,10,0,4,12,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step442443 : Forces 13 101 16 [1,13,8,10,0,4,12,7,0,6,3,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step442444 : Forces 13 101 16 [1,13,8,10,15,4,12,7,0,6,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step442445 : Forces 13 101 16 [1,13,8,10,0,4,12,7,15,6,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step426875 : Forces 13 101 15 [1,13,8,10,0,4,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step442443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391687 : Forces 13 101 14 [1,13,8,10,0,4,12,7,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step426875
  decide +kernel

theorem step391688 : Forces 13 101 14 [1,0,8,10,13,4,12,7,0,6,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step391689 : Forces 13 101 14 [1,0,8,10,0,4,12,7,13,6,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step325009 : Forces 13 101 13 [1,0,8,10,0,4,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step391686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391687⟩, True.intro⟩, True.intro⟩, step391688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325010 : Forces 13 101 13 [1,0,8,10,0,4,0,7,12,6,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step230741 : Forces 13 101 12 [1,0,8,10,0,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step325006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step325007⟩, True.intro⟩, True.intro⟩, step325008⟩, True.intro⟩, step325009⟩, True.intro⟩, step325010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151085 : Forces 13 101 11 [1,0,8,10,0,4,0,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230741
  decide +kernel

theorem step325011 : Forces 13 101 13 [1,0,8,0,10,4,0,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step325012 : Forces 13 101 13 [1,12,8,0,10,4,0,7,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step325013 : Forces 13 101 13 [1,0,8,12,10,4,0,7,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step325014 : Forces 13 101 13 [1,0,8,0,10,4,12,7,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19312812938f1883122082),(2500,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step325015 : Forces 13 101 13 [1,0,8,0,10,4,0,7,12,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d14830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step230742 : Forces 13 101 12 [1,0,8,0,10,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step325011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step325012⟩, True.intro⟩, step325013⟩, True.intro⟩, True.intro⟩, step325014⟩, True.intro⟩, step325015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151086 : Forces 13 101 11 [1,0,8,0,10,4,0,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230742
  decide +kernel

theorem step325016 : Forces 13 101 13 [1,0,8,0,0,4,10,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step325017 : Forces 13 101 13 [1,12,8,0,0,4,10,7,0,6,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step391690 : Forces 13 101 14 [1,0,8,12,0,4,10,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step391691 : Forces 13 101 14 [1,13,8,12,0,4,10,7,0,6,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step391692 : Forces 13 101 14 [1,0,8,12,13,4,10,7,0,6,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391693 : Forces 13 101 14 [1,0,8,12,0,4,10,7,13,6,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step325018 : Forces 13 101 13 [1,0,8,12,0,4,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step391690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391691⟩, True.intro⟩, True.intro⟩, step391692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325019 : Forces 13 101 13 [1,0,8,0,12,4,10,7,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x19312812938f1883122082),(2500,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step325020 : Forces 13 101 13 [1,0,8,0,0,4,10,7,12,6,3,2] [] Required := by
  refine collision 5 8 8 11 21 ?_
  decide +kernel

theorem step230743 : Forces 13 101 12 [1,0,8,0,0,4,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step325016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step325017⟩, True.intro⟩, step325018⟩, step325019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151087 : Forces 13 101 11 [1,0,8,0,0,4,10,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230743
  decide +kernel

theorem step151088 : Forces 13 101 11 [1,0,8,0,0,4,0,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step88714 : Forces 13 101 10 [1,0,8,0,0,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step151083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151084⟩, True.intro⟩, step151085⟩, step151086⟩, True.intro⟩, step151087⟩, True.intro⟩, step151088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42780 : Forces 13 101 9 [1,0,8,0,0,4,0,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88714
  decide +kernel

theorem step151089 : Forces 13 101 11 [1,0,0,8,0,4,0,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step151090 : Forces 13 101 11 [1,10,0,8,0,4,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step325021 : Forces 13 101 13 [1,0,10,8,0,4,0,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step426876 : Forces 13 101 15 [1,12,10,8,0,4,0,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426877 : Forces 13 101 15 [1,12,10,8,14,4,0,7,0,6,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step426878 : Forces 13 101 15 [1,12,10,8,0,4,14,7,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step426879 : Forces 13 101 15 [1,12,10,8,0,4,0,7,14,6,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step391694 : Forces 13 101 14 [1,12,10,8,0,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step426876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426877⟩, True.intro⟩, step426878⟩, True.intro⟩, step426879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325022 : Forces 13 101 13 [1,12,10,8,0,4,0,7,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step391694
  decide +kernel

theorem step325023 : Forces 13 101 13 [1,0,10,8,12,4,0,7,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca1ce4122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step391695 : Forces 13 101 14 [1,0,10,8,0,4,12,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step391696 : Forces 13 101 14 [1,13,10,8,0,4,12,7,0,6,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step426880 : Forces 13 101 15 [1,0,10,8,13,4,12,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step426881 : Forces 13 101 15 [1,14,10,8,13,4,12,7,0,6,3,2] [] Required := by
  refine collision 0 3 3 6 25 ?_
  decide +kernel

theorem step426882 : Forces 13 101 15 [1,0,10,8,13,4,12,7,14,6,3,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step391697 : Forces 13 101 14 [1,0,10,8,13,4,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step426880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step426881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391698 : Forces 13 101 14 [1,0,10,8,0,4,12,7,13,6,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step325024 : Forces 13 101 13 [1,0,10,8,0,4,12,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step391695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step391696⟩, True.intro⟩, True.intro⟩, step391697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325025 : Forces 13 101 13 [1,0,10,8,0,4,0,7,12,6,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step230744 : Forces 13 101 12 [1,0,10,8,0,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step325021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step325022⟩, True.intro⟩, True.intro⟩, step325023⟩, True.intro⟩, step325024⟩, True.intro⟩, step325025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151091 : Forces 13 101 11 [1,0,10,8,0,4,0,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step230744
  decide +kernel

theorem step151092 : Forces 13 101 11 [1,0,0,8,10,4,0,7,0,6,3,2] [] Required := by
  refine priced 20 [(2,p 0xc98941120e61072873906922082),(1,p 0x4a5244739838a1082),(3,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step151093 : Forces 13 101 11 [1,0,0,8,0,4,10,7,0,6,3,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c4472906922082),(1818,p 0x529438a1082),(455,p 0x38a1082),(454,p 0x18c6)] ?_
  decide +kernel

theorem step151094 : Forces 13 101 11 [1,0,0,8,0,4,0,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step88715 : Forces 13 101 10 [1,0,0,8,0,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step151089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151090⟩, step151091⟩, True.intro⟩, step151092⟩, True.intro⟩, step151093⟩, True.intro⟩, step151094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42781 : Forces 13 101 9 [1,0,0,8,0,4,0,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step88715
  decide +kernel

theorem step42782 : Forces 13 101 9 [1,0,0,0,8,4,0,7,0,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc20e51a58e1882),(1666,p 0x1238a1082)] ?_
  decide +kernel

theorem step42783 : Forces 13 101 9 [1,0,0,0,0,4,8,7,0,6,3,2] [] Required := by
  refine priced 10003 [(455,p 0x19312818938b4988a26962882),(227,p 0x19312818938a4988a25922082),(2500,p 0x59238a1082)] ?_
  decide +kernel

theorem step42784 : Forces 13 101 9 [1,0,0,0,0,4,0,7,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step19242 : Forces 13 101 8 [1,0,0,0,0,4,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step42778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42779⟩, step42780⟩, step42781⟩, step42782⟩, True.intro⟩, step42783⟩, True.intro⟩, step42784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19243 : Forces 13 101 8 [1,0,0,0,0,4,0,0,7,6,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1954939889e6922082),(119,p 0x134c839879a4922082),(238,p 0x1344739879a48e1882),(1429,p 0x1344739869638e1882),(238,p 0x133c739869638a1082)] ?_
  decide +kernel

theorem step8785 : Forces 13 101 7 [1,0,0,0,0,4,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step19236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19237⟩, step19238⟩, step19239⟩, step19240⟩, True.intro⟩, step19241⟩, step19242⟩, step19243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8786 : Forces 13 101 7 [1,0,0,0,0,0,4,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x1965925072689e5962882),(1,p 0x1965325072279a4922082),(1,p 0x194d321071e69638e1882)] ?_
  decide +kernel

theorem step42785 : Forces 13 101 9 [1,6,0,0,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
