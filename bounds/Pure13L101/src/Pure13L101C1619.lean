import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42585 : Forces 13 101 9 [1,0,7,6,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step42586 : Forces 13 101 9 [1,8,7,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x6554d120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step42587 : Forces 13 101 9 [1,0,7,6,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step88212 : Forces 13 101 10 [1,0,7,6,0,4,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88213 : Forces 13 101 10 [1,9,7,6,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6594c941c420c3c62902946),(1,p 0x329a6420e21061a2948),(1,p 0x4a52)] ?_
  decide +kernel

theorem step88214 : Forces 13 101 10 [1,0,7,6,9,4,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step150622 : Forces 13 101 11 [1,0,7,6,0,4,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step150623 : Forces 13 101 11 [1,10,7,6,0,4,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step150624 : Forces 13 101 11 [1,0,7,6,10,4,8,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step150625 : Forces 13 101 11 [1,0,7,6,0,4,8,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step150626 : Forces 13 101 11 [1,0,7,6,0,4,8,9,0,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88215 : Forces 13 101 10 [1,0,7,6,0,4,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150623⟩, True.intro⟩, True.intro⟩, step150624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150625⟩, step150626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88216 : Forces 13 101 10 [1,0,7,6,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step88217 : Forces 13 101 10 [1,0,7,6,0,4,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42588 : Forces 13 101 9 [1,0,7,6,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88213⟩, True.intro⟩, True.intro⟩, step88214⟩, True.intro⟩, True.intro⟩, step88215⟩, step88216⟩, step88217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88218 : Forces 13 101 10 [1,0,7,6,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step229909 : Forces 13 101 12 [1,9,7,6,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step229910 : Forces 13 101 12 [1,9,7,6,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step229911 : Forces 13 101 12 [1,9,7,6,0,4,11,8,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step323792 : Forces 13 101 13 [1,9,7,6,0,4,0,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323793 : Forces 13 101 13 [1,9,7,6,12,4,0,8,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323794 : Forces 13 101 13 [1,9,7,6,0,4,12,8,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step323795 : Forces 13 101 13 [1,9,7,6,0,4,0,8,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229912 : Forces 13 101 12 [1,9,7,6,0,4,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step323792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323793⟩, True.intro⟩, step323794⟩, True.intro⟩, True.intro⟩, step323795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229913 : Forces 13 101 12 [1,9,7,6,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150627 : Forces 13 101 11 [1,9,7,6,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step229909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229910⟩, True.intro⟩, step229911⟩, True.intro⟩, step229912⟩, step229913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88219 : Forces 13 101 10 [1,9,7,6,0,4,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150627
  decide +kernel

theorem step88220 : Forces 13 101 10 [1,0,7,6,9,4,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step88221 : Forces 13 101 10 [1,0,7,6,0,4,9,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step150628 : Forces 13 101 11 [1,0,7,6,0,4,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step150629 : Forces 13 101 11 [1,10,7,6,0,4,0,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step150630 : Forces 13 101 11 [1,0,7,6,10,4,0,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step229914 : Forces 13 101 12 [1,0,7,6,0,4,10,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step229915 : Forces 13 101 12 [1,11,7,6,0,4,10,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step229916 : Forces 13 101 12 [1,0,7,6,11,4,10,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step229917 : Forces 13 101 12 [1,0,7,6,0,4,10,8,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step150631 : Forces 13 101 11 [1,0,7,6,0,4,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step229914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step229915⟩, True.intro⟩, True.intro⟩, step229916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150632 : Forces 13 101 11 [1,0,7,6,0,4,0,8,9,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88222 : Forces 13 101 10 [1,0,7,6,0,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step150628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150629⟩, True.intro⟩, True.intro⟩, step150630⟩, True.intro⟩, step150631⟩, True.intro⟩, True.intro⟩, step150632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150633 : Forces 13 101 11 [1,0,7,6,0,4,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150634 : Forces 13 101 11 [1,10,7,6,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xc92941120e61a3148),(1666,p 0x4a523c7398314a)] ?_
  decide +kernel

theorem step150635 : Forces 13 101 11 [1,0,7,6,10,4,0,8,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150636 : Forces 13 101 11 [1,0,7,6,0,4,10,8,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150637 : Forces 13 101 11 [1,0,7,6,0,4,0,8,10,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e61e394818a3122082),(417,p 0x1120e61a314814a3122082),(1250,p 0x39ce14a50a1082),(1250,p 0x39ce)] ?_
  decide +kernel

theorem step88223 : Forces 13 101 10 [1,0,7,6,0,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step150633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150634⟩, True.intro⟩, True.intro⟩, step150635⟩, True.intro⟩, step150636⟩, True.intro⟩, step150637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42589 : Forces 13 101 9 [1,0,7,6,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88219⟩, True.intro⟩, True.intro⟩, step88220⟩, True.intro⟩, step88221⟩, True.intro⟩, step88222⟩, step88223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88224 : Forces 13 101 10 [1,0,7,6,0,4,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e622394814a3162882),(1,p 0x19314926990730f18a4122082),(1,p 0x314a2688e730d14a40e1882)] ?_
  decide +kernel

theorem step229918 : Forces 13 101 12 [1,9,7,6,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step229919 : Forces 13 101 12 [1,9,7,6,11,4,0,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step323796 : Forces 13 101 13 [1,9,7,6,0,4,11,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step323797 : Forces 13 101 13 [1,9,7,6,12,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323798 : Forces 13 101 13 [1,9,7,6,0,4,11,12,8,0,3,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step323799 : Forces 13 101 13 [1,9,7,6,0,4,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229920 : Forces 13 101 12 [1,9,7,6,0,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323797⟩, True.intro⟩, True.intro⟩, step323798⟩, True.intro⟩, step323799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323800 : Forces 13 101 13 [1,9,7,6,0,4,0,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step323801 : Forces 13 101 13 [1,9,7,6,12,4,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step323802 : Forces 13 101 13 [1,9,7,6,0,4,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step323803 : Forces 13 101 13 [1,9,7,6,0,4,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step229921 : Forces 13 101 12 [1,9,7,6,0,4,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step323800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323801⟩, True.intro⟩, step323802⟩, True.intro⟩, True.intro⟩, step323803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229922 : Forces 13 101 12 [1,9,7,6,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150638 : Forces 13 101 11 [1,9,7,6,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step229918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229919⟩, True.intro⟩, step229920⟩, step229921⟩, True.intro⟩, step229922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88225 : Forces 13 101 10 [1,9,7,6,0,4,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150638
  decide +kernel

theorem step88226 : Forces 13 101 10 [1,0,7,6,9,4,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step88227 : Forces 13 101 10 [1,0,7,6,0,4,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step150639 : Forces 13 101 11 [1,0,7,6,0,4,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step150640 : Forces 13 101 11 [1,10,7,6,0,4,0,9,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step150641 : Forces 13 101 11 [1,0,7,6,10,4,0,9,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step150642 : Forces 13 101 11 [1,0,7,6,0,4,10,9,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e314818a3122082)] ?_
  decide +kernel

theorem step150643 : Forces 13 101 11 [1,0,7,6,0,4,0,9,8,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88228 : Forces 13 101 10 [1,0,7,6,0,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step150639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150640⟩, True.intro⟩, True.intro⟩, step150641⟩, True.intro⟩, step150642⟩, True.intro⟩, True.intro⟩, step150643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88229 : Forces 13 101 10 [1,0,7,6,0,4,0,0,8,9,3,2] [] Required := by
  refine priced 10000 [(417,p 0x65524e61e394818a3122082),(416,p 0x55120e61e314818a3122082),(1250,p 0x2688e730d14a40e1882)] ?_
  decide +kernel

theorem step42590 : Forces 13 101 9 [1,0,7,6,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88225⟩, True.intro⟩, True.intro⟩, step88226⟩, True.intro⟩, step88227⟩, step88228⟩, True.intro⟩, step88229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42591 : Forces 13 101 9 [1,0,7,6,0,4,0,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19198 : Forces 13 101 8 [1,0,7,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42586⟩, True.intro⟩, True.intro⟩, step42587⟩, True.intro⟩, step42588⟩, step42589⟩, step42590⟩, step42591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19199 : Forces 13 101 8 [1,0,0,6,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x65965324e612728839069a3082),(416,p 0x65965324e61072873906962882),(834,p 0x194d13c739838a1082),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step42592 : Forces 13 101 9 [1,0,0,6,0,4,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step150644 : Forces 13 101 11 [1,8,0,6,0,4,7,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step323804 : Forces 13 101 13 [1,8,10,6,0,4,7,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step323805 : Forces 13 101 13 [1,8,10,6,12,4,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step323806 : Forces 13 101 13 [1,8,10,6,0,4,7,12,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step390746 : Forces 13 101 14 [1,8,10,6,0,4,7,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390747 : Forces 13 101 14 [1,8,10,6,13,4,7,0,12,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step390748 : Forces 13 101 14 [1,8,10,6,0,4,7,13,12,0,3,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step390749 : Forces 13 101 14 [1,8,10,6,0,4,7,0,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step323807 : Forces 13 101 13 [1,8,10,6,0,4,7,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step390746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390747⟩, True.intro⟩, True.intro⟩, step390748⟩, True.intro⟩, step390749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323808 : Forces 13 101 13 [1,8,10,6,0,4,7,0,0,12,3,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3148),(1,p 0xba6420e21061e3148),(1,p 0x1344841c294a)] ?_
  decide +kernel

theorem step229923 : Forces 13 101 12 [1,8,10,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step323804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323805⟩, True.intro⟩, True.intro⟩, step323806⟩, step323807⟩, step323808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150645 : Forces 13 101 11 [1,8,10,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229923
  decide +kernel

theorem step323809 : Forces 13 101 13 [1,8,0,6,10,4,7,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step323810 : Forces 13 101 13 [1,8,12,6,10,4,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step390750 : Forces 13 101 14 [1,8,0,6,10,4,7,12,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step390751 : Forces 13 101 14 [1,8,13,6,10,4,7,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step442279 : Forces 13 101 16 [1,8,0,6,10,4,7,12,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442280 : Forces 13 101 16 [1,8,15,6,10,4,7,12,13,0,3,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step442281 : Forces 13 101 16 [1,8,0,6,10,4,7,12,13,15,3,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step426324 : Forces 13 101 15 [1,8,0,6,10,4,7,12,13,0,3,2] [] Required := by
  refine splitGap ?_ step442279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390752 : Forces 13 101 14 [1,8,0,6,10,4,7,12,13,0,3,2] [] Required := by
  refine advance 4 6 ?_ step426324
  decide +kernel

theorem step390753 : Forces 13 101 14 [1,8,0,6,10,4,7,12,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step323811 : Forces 13 101 13 [1,8,0,6,10,4,7,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step390750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390752⟩, step390753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390754 : Forces 13 101 14 [1,8,0,6,10,4,7,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390755 : Forces 13 101 14 [1,8,13,6,10,4,7,0,12,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step390756 : Forces 13 101 14 [1,8,0,6,10,4,7,13,12,0,3,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step390757 : Forces 13 101 14 [1,8,0,6,10,4,7,0,12,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step323812 : Forces 13 101 13 [1,8,0,6,10,4,7,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step390754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390756⟩, True.intro⟩, step390757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323813 : Forces 13 101 13 [1,8,0,6,10,4,7,0,0,12,3,2] [] Required := by
  refine priced 8 [(1,p 0x194c841c420c2c418820c2),(1,p 0x1344841c18c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step229924 : Forces 13 101 12 [1,8,0,6,10,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step323809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323811⟩, step323812⟩, step323813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150646 : Forces 13 101 11 [1,8,0,6,10,4,7,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229924
  decide +kernel

theorem step323814 : Forces 13 101 13 [1,8,0,6,0,4,7,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step323815 : Forces 13 101 13 [1,8,12,6,0,4,7,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step390758 : Forces 13 101 14 [1,8,0,6,12,4,7,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step390759 : Forces 13 101 14 [1,8,13,6,12,4,7,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step390760 : Forces 13 101 14 [1,8,0,6,12,4,7,10,13,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390761 : Forces 13 101 14 [1,8,0,6,12,4,7,10,0,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323816 : Forces 13 101 13 [1,8,0,6,12,4,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step390758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390760⟩, step390761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390762 : Forces 13 101 14 [1,8,0,6,0,4,7,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390763 : Forces 13 101 14 [1,8,13,6,0,4,7,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step390764 : Forces 13 101 14 [1,8,0,6,13,4,7,10,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step426325 : Forces 13 101 15 [1,8,0,6,0,4,7,10,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426326 : Forces 13 101 15 [1,8,14,6,0,4,7,10,12,13,3,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step426327 : Forces 13 101 15 [1,8,0,6,14,4,7,10,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step390765 : Forces 13 101 14 [1,8,0,6,0,4,7,10,12,13,3,2] [] Required := by
  refine splitGap ?_ step426325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426326⟩, True.intro⟩, step426327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323817 : Forces 13 101 13 [1,8,0,6,0,4,7,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step390762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390763⟩, True.intro⟩, step390764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323818 : Forces 13 101 13 [1,8,0,6,0,4,7,10,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229925 : Forces 13 101 12 [1,8,0,6,0,4,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step323814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323815⟩, True.intro⟩, step323816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323817⟩, step323818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150647 : Forces 13 101 11 [1,8,0,6,0,4,7,10,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229925
  decide +kernel

theorem step323819 : Forces 13 101 13 [1,8,0,6,0,4,7,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step390766 : Forces 13 101 14 [1,8,12,6,0,4,7,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390767 : Forces 13 101 14 [1,8,12,6,13,4,7,0,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step390768 : Forces 13 101 14 [1,8,12,6,0,4,7,13,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step390769 : Forces 13 101 14 [1,8,12,6,0,4,7,0,10,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step323820 : Forces 13 101 13 [1,8,12,6,0,4,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step390766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390767⟩, True.intro⟩, True.intro⟩, step390768⟩, True.intro⟩, step390769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390770 : Forces 13 101 14 [1,8,0,6,12,4,7,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390771 : Forces 13 101 14 [1,8,13,6,12,4,7,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step390772 : Forces 13 101 14 [1,8,0,6,12,4,7,13,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390773 : Forces 13 101 14 [1,8,0,6,12,4,7,0,10,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323821 : Forces 13 101 13 [1,8,0,6,12,4,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step390770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390772⟩, True.intro⟩, step390773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390774 : Forces 13 101 14 [1,8,0,6,0,4,7,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390775 : Forces 13 101 14 [1,8,13,6,0,4,7,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step390776 : Forces 13 101 14 [1,8,0,6,13,4,7,12,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step390777 : Forces 13 101 14 [1,8,0,6,0,4,7,12,10,13,3,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step323822 : Forces 13 101 13 [1,8,0,6,0,4,7,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step390774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390775⟩, True.intro⟩, step390776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390778 : Forces 13 101 14 [1,8,0,6,0,4,7,0,10,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step390779 : Forces 13 101 14 [1,8,13,6,0,4,7,0,10,12,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step390780 : Forces 13 101 14 [1,8,0,6,13,4,7,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step426328 : Forces 13 101 15 [1,8,0,6,0,4,7,13,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426329 : Forces 13 101 15 [1,8,14,6,0,4,7,13,10,12,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step426330 : Forces 13 101 15 [1,8,0,6,14,4,7,13,10,12,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step390781 : Forces 13 101 14 [1,8,0,6,0,4,7,13,10,12,3,2] [] Required := by
  refine splitGap ?_ step426328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426329⟩, True.intro⟩, step426330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323823 : Forces 13 101 13 [1,8,0,6,0,4,7,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step390778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390779⟩, True.intro⟩, step390780⟩, True.intro⟩, True.intro⟩, step390781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229926 : Forces 13 101 12 [1,8,0,6,0,4,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step323819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323820⟩, True.intro⟩, step323821⟩, True.intro⟩, True.intro⟩, step323822⟩, True.intro⟩, step323823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150648 : Forces 13 101 11 [1,8,0,6,0,4,7,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229926
  decide +kernel

theorem step323824 : Forces 13 101 13 [1,8,0,6,0,4,7,0,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step323825 : Forces 13 101 13 [1,8,12,6,0,4,7,0,0,10,3,2] [] Required := by
  refine priced 5 [(1,p 0xca6420e21061e3148),(1,p 0x4210)] ?_
  decide +kernel

theorem step323826 : Forces 13 101 13 [1,8,0,6,12,4,7,0,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x194c841c420c2c418820c2),(1,p 0x1344841c18c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step426331 : Forces 13 101 15 [1,8,0,6,0,4,7,12,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step426332 : Forces 13 101 15 [1,8,14,6,0,4,7,12,0,10,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448650 : Forces 13 101 17 [1,8,0,6,14,4,7,12,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448651 : Forces 13 101 17 [1,8,16,6,14,4,7,12,0,10,3,2] [] Required := by
  refine collision 0 3 4 7 25 ?_
  decide +kernel

theorem step448652 : Forces 13 101 17 [1,8,0,6,14,4,7,12,16,10,3,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step442282 : Forces 13 101 16 [1,8,0,6,14,4,7,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step448650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426333 : Forces 13 101 15 [1,8,0,6,14,4,7,12,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442282
  decide +kernel

theorem step448653 : Forces 13 101 17 [1,8,0,6,0,4,7,12,14,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step448654 : Forces 13 101 17 [1,8,16,6,0,4,7,12,14,10,3,2] [] Required := by
  refine collision 1 3 8 10 24 ?_
  decide +kernel

theorem step448655 : Forces 13 101 17 [1,8,0,6,16,4,7,12,14,10,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step442283 : Forces 13 101 16 [1,8,0,6,0,4,7,12,14,10,3,2] [] Required := by
  refine splitGap ?_ step448653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448654⟩, True.intro⟩, step448655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426334 : Forces 13 101 15 [1,8,0,6,0,4,7,12,14,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442283
  decide +kernel

theorem step390782 : Forces 13 101 14 [1,8,0,6,0,4,7,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step426331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426332⟩, True.intro⟩, step426333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323827 : Forces 13 101 13 [1,8,0,6,0,4,7,12,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390782
  decide +kernel

theorem step426335 : Forces 13 101 15 [1,8,0,6,0,4,7,0,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step426336 : Forces 13 101 15 [1,8,14,6,0,4,7,0,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step426337 : Forces 13 101 15 [1,8,0,6,14,4,7,0,12,10,3,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step426338 : Forces 13 101 15 [1,8,0,6,0,4,7,14,12,10,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step390783 : Forces 13 101 14 [1,8,0,6,0,4,7,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step426335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426336⟩, True.intro⟩, step426337⟩, True.intro⟩, True.intro⟩, step426338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323828 : Forces 13 101 13 [1,8,0,6,0,4,7,0,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390783
  decide +kernel

theorem step229927 : Forces 13 101 12 [1,8,0,6,0,4,7,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step323824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323825⟩, True.intro⟩, step323826⟩, True.intro⟩, True.intro⟩, step323827⟩, step323828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150649 : Forces 13 101 11 [1,8,0,6,0,4,7,0,0,10,3,2] [] Required := by
  refine advance 5 7 ?_ step229927
  decide +kernel

theorem step88230 : Forces 13 101 10 [1,8,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step150644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150645⟩, True.intro⟩, step150646⟩, True.intro⟩, True.intro⟩, step150647⟩, step150648⟩, step150649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42593 : Forces 13 101 9 [1,8,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88230
  decide +kernel

theorem step88231 : Forces 13 101 10 [1,0,8,6,0,4,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step323829 : Forces 13 101 13 [1,9,8,6,0,4,7,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step323830 : Forces 13 101 13 [1,9,8,6,12,4,7,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step323831 : Forces 13 101 13 [1,9,8,6,0,4,7,12,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step390784 : Forces 13 101 14 [1,9,8,6,0,4,7,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390785 : Forces 13 101 14 [1,9,8,6,13,4,7,0,12,0,3,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step390786 : Forces 13 101 14 [1,9,8,6,0,4,7,13,12,0,3,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step390787 : Forces 13 101 14 [1,9,8,6,0,4,7,0,12,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step323832 : Forces 13 101 13 [1,9,8,6,0,4,7,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step390784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390785⟩, True.intro⟩, True.intro⟩, step390786⟩, True.intro⟩, step390787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323833 : Forces 13 101 13 [1,9,8,6,0,4,7,0,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229928 : Forces 13 101 12 [1,9,8,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step323829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323830⟩, True.intro⟩, True.intro⟩, step323831⟩, step323832⟩, step323833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150650 : Forces 13 101 11 [1,9,8,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229928
  decide +kernel

theorem step88232 : Forces 13 101 10 [1,9,8,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150650
  decide +kernel

theorem step88233 : Forces 13 101 10 [1,0,8,6,9,4,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step150651 : Forces 13 101 11 [1,0,8,6,0,4,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step150652 : Forces 13 101 11 [1,10,8,6,0,4,7,9,0,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step150653 : Forces 13 101 11 [1,0,8,6,10,4,7,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step150654 : Forces 13 101 11 [1,0,8,6,0,4,7,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step150655 : Forces 13 101 11 [1,0,8,6,0,4,7,9,0,10,3,2] [] Required := by
  refine priced 10007 [(455,p 0x64c4a0624e312622414820a31a3082),(2727,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step88234 : Forces 13 101 10 [1,0,8,6,0,4,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step150651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150652⟩, True.intro⟩, True.intro⟩, step150653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150654⟩, step150655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88235 : Forces 13 101 10 [1,0,8,6,0,4,7,0,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88236 : Forces 13 101 10 [1,0,8,6,0,4,7,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step42594 : Forces 13 101 9 [1,0,8,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88232⟩, True.intro⟩, True.intro⟩, step88233⟩, True.intro⟩, True.intro⟩, step88234⟩, step88235⟩, step88236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42595 : Forces 13 101 9 [1,0,0,6,8,4,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step88237 : Forces 13 101 10 [1,0,0,6,0,4,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step323834 : Forces 13 101 13 [1,9,0,6,0,4,7,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step390788 : Forces 13 101 14 [1,9,12,6,0,4,7,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step390789 : Forces 13 101 14 [1,9,12,6,13,4,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step390790 : Forces 13 101 14 [1,9,12,6,0,4,7,8,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step390791 : Forces 13 101 14 [1,9,12,6,0,4,7,8,0,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step323835 : Forces 13 101 13 [1,9,12,6,0,4,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step390788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390790⟩, step390791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323836 : Forces 13 101 13 [1,9,0,6,12,4,7,8,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0xcb2625031271893094944a4844718838c2),(357,p 0x32c94940949c4a4c34418820c2),(715,p 0x6494a420c6)] ?_
  decide +kernel

theorem step390792 : Forces 13 101 14 [1,9,0,6,0,4,7,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390793 : Forces 13 101 14 [1,9,13,6,0,4,7,8,12,0,3,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step390794 : Forces 13 101 14 [1,9,0,6,13,4,7,8,12,0,3,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step426339 : Forces 13 101 15 [1,9,0,6,0,4,7,8,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step426340 : Forces 13 101 15 [1,9,14,6,0,4,7,8,12,13,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step426341 : Forces 13 101 15 [1,9,0,6,14,4,7,8,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step390795 : Forces 13 101 14 [1,9,0,6,0,4,7,8,12,13,3,2] [] Required := by
  refine splitGap ?_ step426339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426340⟩, True.intro⟩, step426341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323837 : Forces 13 101 13 [1,9,0,6,0,4,7,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step390792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390793⟩, True.intro⟩, step390794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step323838 : Forces 13 101 13 [1,9,0,6,0,4,7,8,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step229929 : Forces 13 101 12 [1,9,0,6,0,4,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step323834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323835⟩, True.intro⟩, step323836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step323837⟩, step323838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150656 : Forces 13 101 11 [1,9,0,6,0,4,7,8,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229929
  decide +kernel

theorem step88238 : Forces 13 101 10 [1,9,0,6,0,4,7,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150656
  decide +kernel

theorem step88239 : Forces 13 101 10 [1,0,9,6,0,4,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88240 : Forces 13 101 10 [1,0,0,6,9,4,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step88241 : Forces 13 101 10 [1,0,0,6,0,4,7,8,9,0,3,2] [] Required := by
  refine priced 9998 [(171,p 0x19314918a40c51c628c4c929089e3882),(85,p 0x19314918a40c51c628c4c929079a3082),(1026,p 0x3262923c62904922082),(470,p 0xa1082)] ?_
  decide +kernel

theorem step88242 : Forces 13 101 10 [1,0,0,6,0,4,7,8,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step42596 : Forces 13 101 9 [1,0,0,6,0,4,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88238⟩, step88239⟩, True.intro⟩, step88240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88241⟩, step88242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88243 : Forces 13 101 10 [1,0,0,6,0,4,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step323839 : Forces 13 101 13 [1,9,0,6,0,4,7,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step390796 : Forces 13 101 14 [1,9,12,6,0,4,7,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step390797 : Forces 13 101 14 [1,9,12,6,13,4,7,0,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step390798 : Forces 13 101 14 [1,9,12,6,0,4,7,13,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step390799 : Forces 13 101 14 [1,9,12,6,0,4,7,0,8,13,3,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step323840 : Forces 13 101 13 [1,9,12,6,0,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step390796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390797⟩, True.intro⟩, True.intro⟩, step390798⟩, True.intro⟩, step390799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390800 : Forces 13 101 14 [1,9,0,6,12,4,7,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390801 : Forces 13 101 14 [1,9,13,6,12,4,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step390802 : Forces 13 101 14 [1,9,0,6,12,4,7,13,8,0,3,2] [] Required := by
  refine priced 10005 [(444,p 0x19314918a40c51c628c44718838c2),(223,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step390803 : Forces 13 101 14 [1,9,0,6,12,4,7,0,8,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step323841 : Forces 13 101 13 [1,9,0,6,12,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step390800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390802⟩, True.intro⟩, step390803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390804 : Forces 13 101 14 [1,9,0,6,0,4,7,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step390805 : Forces 13 101 14 [1,9,13,6,0,4,7,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step390806 : Forces 13 101 14 [1,9,0,6,13,4,7,12,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step390807 : Forces 13 101 14 [1,9,0,6,0,4,7,12,8,13,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1e394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step323842 : Forces 13 101 13 [1,9,0,6,0,4,7,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step390804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390805⟩, True.intro⟩, step390806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390808 : Forces 13 101 14 [1,9,0,6,0,4,7,0,8,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step390809 : Forces 13 101 14 [1,9,13,6,0,4,7,0,8,12,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step390810 : Forces 13 101 14 [1,9,0,6,13,4,7,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step390811 : Forces 13 101 14 [1,9,0,6,0,4,7,13,8,12,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step323843 : Forces 13 101 13 [1,9,0,6,0,4,7,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step390808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390809⟩, True.intro⟩, step390810⟩, True.intro⟩, True.intro⟩, step390811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229930 : Forces 13 101 12 [1,9,0,6,0,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step323839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step323840⟩, True.intro⟩, step323841⟩, True.intro⟩, True.intro⟩, step323842⟩, True.intro⟩, step323843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150657 : Forces 13 101 11 [1,9,0,6,0,4,7,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step229930
  decide +kernel

theorem step88244 : Forces 13 101 10 [1,9,0,6,0,4,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150657
  decide +kernel

theorem step88245 : Forces 13 101 10 [1,0,9,6,0,4,7,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e394814a3122082),(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step88246 : Forces 13 101 10 [1,0,0,6,9,4,7,0,8,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step88247 : Forces 13 101 10 [1,0,0,6,0,4,7,9,8,0,3,2] [] Required := by
  refine priced 9998 [(171,p 0x19314918a40c51c628c4c929089e3882),(85,p 0x19314918a40c51c628c4c929079a3082),(1026,p 0x3262923c62904922082),(470,p 0xa1082)] ?_
  decide +kernel

theorem step88248 : Forces 13 101 10 [1,0,0,6,0,4,7,0,8,9,3,2] [] Required := by
  refine priced 10001 [(233,p 0x64a41c4a0c4472905922082),(930,p 0x4c941c420c3c62904922082),(697,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step42597 : Forces 13 101 9 [1,0,0,6,0,4,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88244⟩, step88245⟩, True.intro⟩, step88246⟩, True.intro⟩, True.intro⟩, step88247⟩, True.intro⟩, step88248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42598 : Forces 13 101 9 [1,0,0,6,0,4,7,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19200 : Forces 13 101 8 [1,0,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42593⟩, step42594⟩, True.intro⟩, step42595⟩, True.intro⟩, True.intro⟩, step42596⟩, step42597⟩, step42598⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
