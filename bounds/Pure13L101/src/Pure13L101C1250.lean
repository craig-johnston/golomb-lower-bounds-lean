import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7793 : Forces 13 101 7 [1,0,0,0,0,3,0,0,0,4,5,2] [6] Required := by
  refine priced 18 [(1,p 0x6594c939889e5962882),(1,p 0x6534c839879a4922082),(1,p 0x4d344739869638e1882)] ?_
  decide +kernel

theorem step7794 : Forces 13 101 7 [1,6,0,0,0,3,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step37464 : Forces 13 101 9 [1,0,6,0,0,3,0,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step37465 : Forces 13 101 9 [1,8,6,0,0,3,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step37466 : Forces 13 101 9 [1,0,6,8,0,3,0,0,0,4,5,2] [] Required := by
  refine priced 10003 [(714,p 0x1965120e61e314818a3122082),(715,p 0x1955120e61e314818a3122082),(714,p 0x44f1ce60a1082),(714,p 0x4210)] ?_
  decide +kernel

theorem step37467 : Forces 13 101 9 [1,0,6,0,8,3,0,0,0,4,5,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step37468 : Forces 13 101 9 [1,0,6,0,0,3,8,0,0,4,5,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step139126 : Forces 13 101 11 [1,0,6,0,0,3,0,8,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step139127 : Forces 13 101 11 [1,10,6,0,0,3,0,8,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step139128 : Forces 13 101 11 [1,0,6,10,0,3,0,8,0,4,5,2] [] Required := by
  refine priced 10001 [(938,p 0xc98941120e61e314818a3122082),(312,p 0xc94941120e61e314818a3122082),(625,p 0x25292241cc18a50e1882),(1250,p 0x39ce)] ?_
  decide +kernel

theorem step139129 : Forces 13 101 11 [1,0,6,0,10,3,0,8,0,4,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step139130 : Forces 13 101 11 [1,0,6,0,0,3,10,8,0,4,5,2] [] Required := by
  refine priced 10006 [(385,p 0xc98940c49c624c55120831a3082),(1538,p 0x525234910830e1882)] ?_
  decide +kernel

theorem step139131 : Forces 13 101 11 [1,0,6,0,0,3,0,8,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step78838 : Forces 13 101 10 [1,0,6,0,0,3,0,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step139126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139127⟩, True.intro⟩, step139128⟩, step139129⟩, True.intro⟩, step139130⟩, True.intro⟩, step139131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37469 : Forces 13 101 9 [1,0,6,0,0,3,0,8,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step78838
  decide +kernel

theorem step37470 : Forces 13 101 9 [1,0,6,0,0,3,0,0,8,4,5,2] [] Required := by
  refine priced 10001 [(143,p 0xcaa51cc44f1c83122082),(571,p 0xaa641cc3cd1883122082),(572,p 0xaa241cc3cd10830e1882),(285,p 0xa9e39cc34910830e1882),(572,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16847 : Forces 13 101 8 [1,0,6,0,0,3,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step37464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37465⟩, True.intro⟩, step37466⟩, step37467⟩, True.intro⟩, step37468⟩, step37469⟩, step37470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7795 : Forces 13 101 7 [1,0,6,0,0,3,0,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step16847
  decide +kernel

theorem step37471 : Forces 13 101 9 [1,0,0,6,0,3,0,0,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step37472 : Forces 13 101 9 [1,8,0,6,0,3,0,0,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step37473 : Forces 13 101 9 [1,0,8,6,0,3,0,0,0,4,5,2] [] Required := by
  refine priced 10003 [(714,p 0x1965120e61e314818a3122082),(715,p 0x1955120e61e314818a3122082),(714,p 0x44f1ce60a1082),(714,p 0x4210)] ?_
  decide +kernel

theorem step37474 : Forces 13 101 9 [1,0,0,6,8,3,0,0,0,4,5,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step37475 : Forces 13 101 9 [1,0,0,6,0,3,8,0,0,4,5,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step139132 : Forces 13 101 11 [1,0,0,6,0,3,0,8,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step139133 : Forces 13 101 11 [1,10,0,6,0,3,0,8,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step139134 : Forces 13 101 11 [1,0,10,6,0,3,0,8,0,4,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314814a3122082),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step139135 : Forces 13 101 11 [1,0,0,6,10,3,0,8,0,4,5,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941120e61072873906922082),(1111,p 0x4a523c739838a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step139136 : Forces 13 101 11 [1,0,0,6,0,3,10,8,0,4,5,2] [] Required := by
  refine priced 10003 [(667,p 0xc98940a49c4a4c4472906922082),(1333,p 0x525234529048a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step139137 : Forces 13 101 11 [1,0,0,6,0,3,0,8,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step78839 : Forces 13 101 10 [1,0,0,6,0,3,0,8,0,4,5,2] [] Required := by
  refine splitGap ?_ step139132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139133⟩, step139134⟩, True.intro⟩, step139135⟩, True.intro⟩, step139136⟩, True.intro⟩, step139137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37476 : Forces 13 101 9 [1,0,0,6,0,3,0,8,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step78839
  decide +kernel

theorem step37477 : Forces 13 101 9 [1,0,0,6,0,3,0,0,8,4,5,2] [] Required := by
  refine priced 10003 [(556,p 0xcaa49cc4472906922082),(555,p 0x9a641cc3c62904922082),(556,p 0x99e39cc34629048e1882)] ?_
  decide +kernel

theorem step16848 : Forces 13 101 8 [1,0,0,6,0,3,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step37471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37472⟩, step37473⟩, True.intro⟩, step37474⟩, True.intro⟩, step37475⟩, step37476⟩, step37477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7796 : Forces 13 101 7 [1,0,0,6,0,3,0,0,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step16848
  decide +kernel

theorem step7797 : Forces 13 101 7 [1,0,0,0,6,3,0,0,0,4,5,2] [] Required := by
  refine collision 4 6 9 11 9 ?_
  decide +kernel

theorem step7798 : Forces 13 101 7 [1,0,0,0,0,3,6,0,0,4,5,2] [] Required := by
  refine collision 5 7 9 11 9 ?_
  decide +kernel

theorem step37478 : Forces 13 101 9 [1,0,0,0,0,3,0,6,0,4,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step37479 : Forces 13 101 9 [1,8,0,0,0,3,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step139138 : Forces 13 101 11 [1,0,8,0,0,3,0,6,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step139139 : Forces 13 101 11 [1,10,8,0,0,3,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step308931 : Forces 13 101 13 [1,0,8,10,0,3,0,6,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step420443 : Forces 13 101 15 [1,12,8,10,0,3,0,6,0,4,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420444 : Forces 13 101 15 [1,12,8,10,14,3,0,6,0,4,5,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839839ca)] ?_
  decide +kernel

theorem step420445 : Forces 13 101 15 [1,12,8,10,0,3,14,6,0,4,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step420446 : Forces 13 101 15 [1,12,8,10,0,3,0,6,14,4,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step380940 : Forces 13 101 14 [1,12,8,10,0,3,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step420443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420444⟩, True.intro⟩, step420445⟩, True.intro⟩, step420446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308932 : Forces 13 101 13 [1,12,8,10,0,3,0,6,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step380940
  decide +kernel

theorem step308933 : Forces 13 101 13 [1,0,8,10,12,3,0,6,0,4,5,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step308934 : Forces 13 101 13 [1,0,8,10,0,3,12,6,0,4,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step308935 : Forces 13 101 13 [1,0,8,10,0,3,0,6,12,4,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step216167 : Forces 13 101 12 [1,0,8,10,0,3,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step308931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step308932⟩, True.intro⟩, True.intro⟩, step308933⟩, True.intro⟩, step308934⟩, True.intro⟩, step308935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139140 : Forces 13 101 11 [1,0,8,10,0,3,0,6,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step216167
  decide +kernel

theorem step139141 : Forces 13 101 11 [1,0,8,0,10,3,0,6,0,4,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step139142 : Forces 13 101 11 [1,0,8,0,0,3,10,6,0,4,5,2] [] Required := by
  refine priced 10006 [(385,p 0xc98940c49c624c55120831a3082),(1538,p 0x525234910830e1882)] ?_
  decide +kernel

theorem step139143 : Forces 13 101 11 [1,0,8,0,0,3,0,6,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step78840 : Forces 13 101 10 [1,0,8,0,0,3,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step139138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139139⟩, True.intro⟩, step139140⟩, step139141⟩, True.intro⟩, step139142⟩, True.intro⟩, step139143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37480 : Forces 13 101 9 [1,0,8,0,0,3,0,6,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step78840
  decide +kernel

theorem step139144 : Forces 13 101 11 [1,0,0,8,0,3,0,6,0,4,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step139145 : Forces 13 101 11 [1,10,0,8,0,3,0,6,0,4,5,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step308936 : Forces 13 101 13 [1,0,10,8,0,3,0,6,0,4,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step420447 : Forces 13 101 15 [1,12,10,8,0,3,0,6,0,4,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420448 : Forces 13 101 15 [1,12,10,8,14,3,0,6,0,4,5,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step420449 : Forces 13 101 15 [1,12,10,8,0,3,14,6,0,4,5,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step420450 : Forces 13 101 15 [1,12,10,8,0,3,0,6,14,4,5,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step380941 : Forces 13 101 14 [1,12,10,8,0,3,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step420447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420448⟩, True.intro⟩, step420449⟩, True.intro⟩, step420450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308937 : Forces 13 101 13 [1,12,10,8,0,3,0,6,0,4,5,2] [] Required := by
  refine advance 0 2 ?_ step380941
  decide +kernel

theorem step308938 : Forces 13 101 13 [1,0,10,8,12,3,0,6,0,4,5,2] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca1ce4122082)] ?_
  decide +kernel

theorem step308939 : Forces 13 101 13 [1,0,10,8,0,3,12,6,0,4,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step308940 : Forces 13 101 13 [1,0,10,8,0,3,0,6,12,4,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step216168 : Forces 13 101 12 [1,0,10,8,0,3,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step308936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step308937⟩, True.intro⟩, True.intro⟩, step308938⟩, True.intro⟩, step308939⟩, True.intro⟩, step308940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139146 : Forces 13 101 11 [1,0,10,8,0,3,0,6,0,4,5,2] [] Required := by
  refine advance 9 12 ?_ step216168
  decide +kernel

theorem step139147 : Forces 13 101 11 [1,0,0,8,10,3,0,6,0,4,5,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98941120e61072873906922082),(1111,p 0x4a523c739838a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step139148 : Forces 13 101 11 [1,0,0,8,0,3,10,6,0,4,5,2] [] Required := by
  refine priced 10003 [(667,p 0xc98940a49c4a4c4472906922082),(1333,p 0x525234529048a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step139149 : Forces 13 101 11 [1,0,0,8,0,3,0,6,10,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step78841 : Forces 13 101 10 [1,0,0,8,0,3,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step139144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139145⟩, step139146⟩, True.intro⟩, step139147⟩, True.intro⟩, step139148⟩, True.intro⟩, step139149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37481 : Forces 13 101 9 [1,0,0,8,0,3,0,6,0,4,5,2] [] Required := by
  refine advance 9 11 ?_ step78841
  decide +kernel

theorem step37482 : Forces 13 101 9 [1,0,0,0,8,3,0,6,0,4,5,2] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step37483 : Forces 13 101 9 [1,0,0,0,0,3,8,6,0,4,5,2] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step37484 : Forces 13 101 9 [1,0,0,0,0,3,0,6,8,4,5,2] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step16849 : Forces 13 101 8 [1,0,0,0,0,3,0,6,0,4,5,2] [] Required := by
  refine splitGap ?_ step37478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37479⟩, step37480⟩, step37481⟩, step37482⟩, True.intro⟩, step37483⟩, True.intro⟩, step37484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7799 : Forces 13 101 7 [1,0,0,0,0,3,0,6,0,4,5,2] [] Required := by
  refine advance 10 12 ?_ step16849
  decide +kernel

theorem step7800 : Forces 13 101 7 [1,0,0,0,0,3,0,0,6,4,5,2] [] Required := by
  refine priced 9997 [(45,p 0x195cb3989a279a3082),(128,p 0x195cb3988a269a3082),(45,p 0x1954a39889e69a3082),(21,p 0x1944839889e6922082),(12,p 0x1944839889a4922082),(145,p 0x1944839879a4922082),(762,p 0x1544839879a4922082),(21,p 0x1544839879a48e1882),(157,p 0x1544839879a38e1882),(20,p 0x1344839879a38e1882),(140,p 0x1144839879a38e1882),(66,p 0x1144839869238e1882),(140,p 0x113c739869238e1882)] ?_
  decide +kernel

theorem step3042 : Forces 13 101 6 [1,0,0,0,0,3,0,0,0,4,5,2] [] Required := by
  refine splitGap ?_ step7793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7794⟩, step7795⟩, step7796⟩, step7797⟩, True.intro⟩, step7798⟩, step7799⟩, step7800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3043 : Forces 13 101 6 [1,0,0,0,0,3,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step3044 : Forces 13 101 6 [1,5,0,0,0,3,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step16850 : Forces 13 101 8 [1,0,5,0,0,3,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step78842 : Forces 13 101 10 [1,7,5,0,0,3,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step78843 : Forces 13 101 10 [1,7,5,9,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step78844 : Forces 13 101 10 [1,7,5,0,9,3,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78845 : Forces 13 101 10 [1,7,5,0,0,3,9,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step139150 : Forces 13 101 11 [1,7,5,0,0,3,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step139151 : Forces 13 101 11 [1,7,5,10,0,3,0,9,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step139152 : Forces 13 101 11 [1,7,5,0,10,3,0,9,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step139153 : Forces 13 101 11 [1,7,5,0,0,3,10,9,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step216169 : Forces 13 101 12 [1,7,5,0,0,3,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step420451 : Forces 13 101 15 [1,7,5,11,0,3,0,9,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step439434 : Forces 13 101 16 [1,7,5,11,14,3,0,9,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439435 : Forces 13 101 16 [1,7,5,11,14,3,15,9,10,0,4,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step439436 : Forces 13 101 16 [1,7,5,11,14,3,0,9,10,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step420452 : Forces 13 101 15 [1,7,5,11,14,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step439434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439435⟩, True.intro⟩, True.intro⟩, step439436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420453 : Forces 13 101 15 [1,7,5,11,0,3,14,9,10,0,4,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step420454 : Forces 13 101 15 [1,7,5,11,0,3,0,9,10,14,4,2] [] Required := by
  refine collision 0 4 8 10 24 ?_
  decide +kernel

theorem step380942 : Forces 13 101 14 [1,7,5,11,0,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step420451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420452⟩, True.intro⟩, step420453⟩, True.intro⟩, True.intro⟩, step420454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308941 : Forces 13 101 13 [1,7,5,11,0,3,0,9,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step380942
  decide +kernel

theorem step216170 : Forces 13 101 12 [1,7,5,11,0,3,0,9,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step308941
  decide +kernel

theorem step439437 : Forces 13 101 16 [1,7,5,0,11,3,0,9,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447215 : Forces 13 101 17 [1,7,5,15,11,3,0,9,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447216 : Forces 13 101 17 [1,7,5,15,11,3,16,9,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step447217 : Forces 13 101 17 [1,7,5,15,11,3,0,9,10,16,4,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step439438 : Forces 13 101 16 [1,7,5,15,11,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step447215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447216⟩, True.intro⟩, True.intro⟩, step447217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447218 : Forces 13 101 17 [1,7,5,0,11,3,15,9,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447219 : Forces 13 101 17 [1,7,5,16,11,3,15,9,10,0,4,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step450002 : Forces 13 101 18 [1,7,5,0,11,3,15,9,10,16,4,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450003 : Forces 13 101 18 [1,7,5,17,11,3,15,9,10,16,4,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step447220 : Forces 13 101 17 [1,7,5,0,11,3,15,9,10,16,4,2] [] Required := by
  refine splitGap ?_ step450002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439439 : Forces 13 101 16 [1,7,5,0,11,3,15,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step447218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439440 : Forces 13 101 16 [1,7,5,0,11,3,0,9,10,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step420455 : Forces 13 101 15 [1,7,5,0,11,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step439437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439438⟩, True.intro⟩, True.intro⟩, step439439⟩, True.intro⟩, True.intro⟩, step439440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380943 : Forces 13 101 14 [1,7,5,0,11,3,0,9,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420455
  decide +kernel

theorem step308942 : Forces 13 101 13 [1,7,5,0,11,3,0,9,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step380943
  decide +kernel

theorem step216171 : Forces 13 101 12 [1,7,5,0,11,3,0,9,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step308942
  decide +kernel

theorem step216172 : Forces 13 101 12 [1,7,5,0,0,3,11,9,10,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xc5286922106),(1,p 0xa5286922106)] ?_
  decide +kernel

theorem step216173 : Forces 13 101 12 [1,7,5,0,0,3,0,9,10,11,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(1667,p 0x6922106)] ?_
  decide +kernel

theorem step139154 : Forces 13 101 11 [1,7,5,0,0,3,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step216169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216170⟩, step216171⟩, True.intro⟩, step216172⟩, True.intro⟩, True.intro⟩, step216173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139155 : Forces 13 101 11 [1,7,5,0,0,3,0,9,0,10,4,2] [] Required := by
  refine priced 10000 [(909,p 0xa9294111ce61a58841842082102),(455,p 0x2a4a504473986922106),(1363,p 0x2a4a503c73986922106),(1364,p 0x12948f1ce61a2108),(454,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step78846 : Forces 13 101 10 [1,7,5,0,0,3,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step139150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139151⟩, step139152⟩, True.intro⟩, step139153⟩, True.intro⟩, step139154⟩, step139155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139156 : Forces 13 101 11 [1,7,5,0,0,3,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step216174 : Forces 13 101 12 [1,7,5,10,0,3,0,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216175 : Forces 13 101 12 [1,7,5,10,11,3,0,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step216176 : Forces 13 101 12 [1,7,5,10,0,3,11,0,9,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x14a508420314a),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step420456 : Forces 13 101 15 [1,7,5,10,0,3,0,11,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step420457 : Forces 13 101 15 [1,7,5,10,14,3,0,11,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447221 : Forces 13 101 17 [1,7,5,10,0,3,14,11,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447222 : Forces 13 101 17 [1,7,5,10,16,3,14,11,9,0,4,2] [] Required := by
  refine collision 2 6 6 9 34 ?_
  decide +kernel

theorem step447223 : Forces 13 101 17 [1,7,5,10,0,3,14,11,9,16,4,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step439441 : Forces 13 101 16 [1,7,5,10,0,3,14,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step447221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420458 : Forces 13 101 15 [1,7,5,10,0,3,14,11,9,0,4,2] [] Required := by
  refine advance 2 4 ?_ step439441
  decide +kernel

theorem step420459 : Forces 13 101 15 [1,7,5,10,0,3,0,11,9,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step380944 : Forces 13 101 14 [1,7,5,10,0,3,0,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step420456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420457⟩, True.intro⟩, step420458⟩, True.intro⟩, True.intro⟩, step420459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308943 : Forces 13 101 13 [1,7,5,10,0,3,0,11,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step380944
  decide +kernel

theorem step216177 : Forces 13 101 12 [1,7,5,10,0,3,0,11,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step308943
  decide +kernel

theorem step216178 : Forces 13 101 12 [1,7,5,10,0,3,0,0,9,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step139157 : Forces 13 101 11 [1,7,5,10,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step216174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216175⟩, True.intro⟩, step216176⟩, step216177⟩, True.intro⟩, step216178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139158 : Forces 13 101 11 [1,7,5,0,10,3,0,0,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step139159 : Forces 13 101 11 [1,7,5,0,0,3,10,0,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step216179 : Forces 13 101 12 [1,7,5,0,0,3,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step420460 : Forces 13 101 15 [1,7,5,11,0,3,0,10,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step439442 : Forces 13 101 16 [1,7,5,11,14,3,0,10,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439443 : Forces 13 101 16 [1,7,5,11,14,3,15,10,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step439444 : Forces 13 101 16 [1,7,5,11,14,3,0,10,9,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step420461 : Forces 13 101 15 [1,7,5,11,14,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step439442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439443⟩, True.intro⟩, True.intro⟩, step439444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420462 : Forces 13 101 15 [1,7,5,11,0,3,14,10,9,0,4,2] [] Required := by
  refine collision 0 4 6 8 24 ?_
  decide +kernel

theorem step420463 : Forces 13 101 15 [1,7,5,11,0,3,0,10,9,14,4,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step380945 : Forces 13 101 14 [1,7,5,11,0,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step420460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420461⟩, True.intro⟩, step420462⟩, True.intro⟩, True.intro⟩, step420463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308944 : Forces 13 101 13 [1,7,5,11,0,3,0,10,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step380945
  decide +kernel

theorem step216180 : Forces 13 101 12 [1,7,5,11,0,3,0,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step308944
  decide +kernel

theorem step439445 : Forces 13 101 16 [1,7,5,0,11,3,0,10,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447224 : Forces 13 101 17 [1,7,5,15,11,3,0,10,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447225 : Forces 13 101 17 [1,7,5,15,11,3,16,10,9,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step447226 : Forces 13 101 17 [1,7,5,15,11,3,0,10,9,16,4,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step439446 : Forces 13 101 16 [1,7,5,15,11,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step447224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447225⟩, True.intro⟩, True.intro⟩, step447226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447227 : Forces 13 101 17 [1,7,5,0,11,3,15,10,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447228 : Forces 13 101 17 [1,7,5,16,11,3,15,10,9,0,4,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step447229 : Forces 13 101 17 [1,7,5,0,11,3,15,10,9,16,4,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step439447 : Forces 13 101 16 [1,7,5,0,11,3,15,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step447227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439448 : Forces 13 101 16 [1,7,5,0,11,3,0,10,9,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step420464 : Forces 13 101 15 [1,7,5,0,11,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step439445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439446⟩, True.intro⟩, True.intro⟩, step439447⟩, True.intro⟩, True.intro⟩, step439448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380946 : Forces 13 101 14 [1,7,5,0,11,3,0,10,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420464
  decide +kernel

theorem step308945 : Forces 13 101 13 [1,7,5,0,11,3,0,10,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step380946
  decide +kernel

theorem step216181 : Forces 13 101 12 [1,7,5,0,11,3,0,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step308945
  decide +kernel

theorem step439449 : Forces 13 101 16 [1,7,5,0,0,3,11,10,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step447230 : Forces 13 101 17 [1,7,5,15,0,3,11,10,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447231 : Forces 13 101 17 [1,7,5,15,16,3,11,10,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step447232 : Forces 13 101 17 [1,7,5,15,0,3,11,10,9,16,4,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step439450 : Forces 13 101 16 [1,7,5,15,0,3,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step447230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447233 : Forces 13 101 17 [1,7,5,0,15,3,11,10,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447234 : Forces 13 101 17 [1,7,5,16,15,3,11,10,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step447235 : Forces 13 101 17 [1,7,5,0,15,3,11,10,9,16,4,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step439451 : Forces 13 101 16 [1,7,5,0,15,3,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step447233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439452 : Forces 13 101 16 [1,7,5,0,0,3,11,10,9,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step420465 : Forces 13 101 15 [1,7,5,0,0,3,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step439449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439450⟩, step439451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380947 : Forces 13 101 14 [1,7,5,0,0,3,11,10,9,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420465
  decide +kernel

theorem step308946 : Forces 13 101 13 [1,7,5,0,0,3,11,10,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step380947
  decide +kernel

theorem step216182 : Forces 13 101 12 [1,7,5,0,0,3,11,10,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step308946
  decide +kernel

theorem step216183 : Forces 13 101 12 [1,7,5,0,0,3,0,10,9,11,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(1667,p 0x6922106)] ?_
  decide +kernel

theorem step139160 : Forces 13 101 11 [1,7,5,0,0,3,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step216179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216180⟩, step216181⟩, True.intro⟩, step216182⟩, True.intro⟩, True.intro⟩, step216183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139161 : Forces 13 101 11 [1,7,5,0,0,3,0,0,9,10,4,2] [] Required := by
  refine priced 2 [(1,p 0x113c73986922106)] ?_
  decide +kernel

theorem step78847 : Forces 13 101 10 [1,7,5,0,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step139156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139157⟩, step139158⟩, True.intro⟩, step139159⟩, step139160⟩, True.intro⟩, step139161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78848 : Forces 13 101 10 [1,7,5,0,0,3,0,0,0,9,4,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step37485 : Forces 13 101 9 [1,7,5,0,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78843⟩, step78844⟩, True.intro⟩, step78845⟩, step78846⟩, step78847⟩, step78848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16851 : Forces 13 101 8 [1,7,5,0,0,3,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step37485
  decide +kernel

theorem step37486 : Forces 13 101 9 [1,0,5,7,0,3,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step37487 : Forces 13 101 9 [1,8,5,7,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step37488 : Forces 13 101 9 [1,0,5,7,8,3,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step78849 : Forces 13 101 10 [1,0,5,7,0,3,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step78850 : Forces 13 101 10 [1,9,5,7,0,3,8,0,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x65954941c4a0c3c72903146),(1,p 0x6594c941c4a0c3c62902946),(1,p 0xca68908388418314a)] ?_
  decide +kernel

theorem step78851 : Forces 13 101 10 [1,0,5,7,9,3,8,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step139162 : Forces 13 101 11 [1,0,5,7,0,3,8,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step139163 : Forces 13 101 11 [1,10,5,7,0,3,8,9,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step139164 : Forces 13 101 11 [1,0,5,7,10,3,8,9,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step139165 : Forces 13 101 11 [1,0,5,7,0,3,8,9,10,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x32629229482239481ca3122082),(2,p 0x32629229481e314814a3122082),(1,p 0x1931491e314814a3122082),(1,p 0xc98a48f18a4122082)] ?_
  decide +kernel

theorem step380948 : Forces 13 101 14 [1,0,5,7,0,3,8,9,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step380949 : Forces 13 101 14 [1,13,5,7,0,3,8,9,0,10,4,2] [] Required := by
  refine collision 0 2 9 11 14 ?_
  decide +kernel

theorem step380950 : Forces 13 101 14 [1,0,5,7,13,3,8,9,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step380951 : Forces 13 101 14 [1,0,5,7,0,3,8,9,13,10,4,2] [] Required := by
  refine priced 10003 [(417,p 0x22414818a31a3082),(833,p 0xf18a4122082),(417,p 0xa1082)] ?_
  decide +kernel

theorem step308947 : Forces 13 101 13 [1,0,5,7,0,3,8,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step380948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step380949⟩, True.intro⟩, True.intro⟩, step380950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216184 : Forces 13 101 12 [1,0,5,7,0,3,8,9,0,10,4,2] [] Required := by
  refine advance 2 4 ?_ step308947
  decide +kernel

theorem step139166 : Forces 13 101 11 [1,0,5,7,0,3,8,9,0,10,4,2] [] Required := by
  refine advance 5 7 ?_ step216184
  decide +kernel

theorem step78852 : Forces 13 101 10 [1,0,5,7,0,3,8,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step139162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139163⟩, True.intro⟩, True.intro⟩, step139164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139165⟩, step139166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78853 : Forces 13 101 10 [1,0,5,7,0,3,8,0,9,0,4,2] [] Required := by
  refine priced 10002 [(185,p 0x1931492a4a0e250622394818a3122082),(185,p 0x1931492a4a0e25061e314818a3122082),(186,p 0x1931492a4a0e25061e314814a3122082),(370,p 0x193149264a0e25061e314814a3122082),(370,p 0xc98a493250710830f18a4122082),(185,p 0xc96a493250710830f18a4122082),(186,p 0xc94a493250710830f18a4122082)] ?_
  decide +kernel

theorem step139167 : Forces 13 101 11 [1,0,5,7,0,3,8,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step139168 : Forces 13 101 11 [1,10,5,7,0,3,8,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step139169 : Forces 13 101 11 [1,0,5,7,10,3,8,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step420466 : Forces 13 101 15 [1,0,5,7,0,3,8,10,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step420467 : Forces 13 101 15 [1,14,5,7,0,3,8,10,0,9,4,2] [] Required := by
  refine collision 0 2 9 12 15 ?_
  decide +kernel

theorem step420468 : Forces 13 101 15 [1,0,5,7,14,3,8,10,0,9,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step420469 : Forces 13 101 15 [1,0,5,7,0,3,8,10,14,9,4,2] [] Required := by
  refine priced 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step380952 : Forces 13 101 14 [1,0,5,7,0,3,8,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step420466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step420467⟩, True.intro⟩, True.intro⟩, step420468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308948 : Forces 13 101 13 [1,0,5,7,0,3,8,10,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step380952
  decide +kernel

theorem step216185 : Forces 13 101 12 [1,0,5,7,0,3,8,10,0,9,4,2] [] Required := by
  refine advance 2 4 ?_ step308948
  decide +kernel

theorem step139170 : Forces 13 101 11 [1,0,5,7,0,3,8,10,0,9,4,2] [] Required := by
  refine advance 5 7 ?_ step216185
  decide +kernel

theorem step139171 : Forces 13 101 11 [1,0,5,7,0,3,8,0,10,9,4,2] [] Required := by
  refine priced 10002 [(196,p 0x32520e25061e39481ca3122082),(98,p 0x32520e25061e394818a3122082),(196,p 0x2a4a0e21061e394818a3122082),(1177,p 0x13250710830f18a4122082)] ?_
  decide +kernel

theorem step78854 : Forces 13 101 10 [1,0,5,7,0,3,8,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step139167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139168⟩, True.intro⟩, True.intro⟩, step139169⟩, True.intro⟩, True.intro⟩, step139170⟩, step139171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37489 : Forces 13 101 9 [1,0,5,7,0,3,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step78849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78850⟩, True.intro⟩, True.intro⟩, step78851⟩, True.intro⟩, True.intro⟩, step78852⟩, step78853⟩, step78854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78855 : Forces 13 101 10 [1,0,5,7,0,3,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step78856 : Forces 13 101 10 [1,9,5,7,0,3,0,8,0,0,4,2] [] Required := by
  refine priced 10001 [(213,p 0x1964c4a0992730f18a40c51862883142),(425,p 0x65525282241cc3462903146),(1277,p 0x32a92941120e61a2948),(425,p 0x32992941120e61a2948),(1915,p 0x4a52)] ?_
  decide +kernel

theorem step78857 : Forces 13 101 10 [1,0,5,7,9,3,0,8,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step78858 : Forces 13 101 10 [1,0,5,7,0,3,9,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step78859 : Forces 13 101 10 [1,0,5,7,0,3,0,8,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step139172 : Forces 13 101 11 [1,0,5,7,0,3,0,8,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step139173 : Forces 13 101 11 [1,10,5,7,0,3,0,8,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step139174 : Forces 13 101 11 [1,0,5,7,10,3,0,8,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step139175 : Forces 13 101 11 [1,0,5,7,0,3,10,8,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step139176 : Forces 13 101 11 [1,0,5,7,0,3,0,8,10,9,4,2] [] Required := by
  refine priced 10000 [(1250,p 0x1120e61e314818a3122082),(625,p 0x2241cc18a50e1882),(1250,p 0x39ce)] ?_
  decide +kernel

theorem step78860 : Forces 13 101 10 [1,0,5,7,0,3,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step139172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139173⟩, True.intro⟩, True.intro⟩, step139174⟩, True.intro⟩, step139175⟩, True.intro⟩, step139176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37490 : Forces 13 101 9 [1,0,5,7,0,3,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step78855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78856⟩, True.intro⟩, True.intro⟩, step78857⟩, True.intro⟩, step78858⟩, True.intro⟩, step78859⟩, step78860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37491 : Forces 13 101 9 [1,0,5,7,0,3,0,0,8,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step37492 : Forces 13 101 9 [1,0,5,7,0,3,0,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step16852 : Forces 13 101 8 [1,0,5,7,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step37486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37487⟩, True.intro⟩, True.intro⟩, step37488⟩, True.intro⟩, step37489⟩, step37490⟩, step37491⟩, step37492⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
