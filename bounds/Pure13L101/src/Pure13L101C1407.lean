import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39842 : Forces 13 101 9 [1,0,7,0,0,5,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step143836 : Forces 13 101 11 [1,8,7,0,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step221866 : Forces 13 101 12 [1,8,7,10,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221867 : Forces 13 101 12 [1,8,7,10,11,5,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step221868 : Forces 13 101 12 [1,8,7,10,0,5,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315037 : Forces 13 101 13 [1,8,7,10,0,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315038 : Forces 13 101 13 [1,8,7,10,12,5,0,3,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step315039 : Forces 13 101 13 [1,8,7,10,0,5,12,3,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step315040 : Forces 13 101 13 [1,8,7,10,0,5,0,3,11,12,4,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step221869 : Forces 13 101 12 [1,8,7,10,0,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step315037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315038⟩, True.intro⟩, step315039⟩, True.intro⟩, True.intro⟩, step315040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221870 : Forces 13 101 12 [1,8,7,10,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step143837 : Forces 13 101 11 [1,8,7,10,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221867⟩, True.intro⟩, step221868⟩, True.intro⟩, step221869⟩, step221870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143838 : Forces 13 101 11 [1,8,7,0,10,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step143839 : Forces 13 101 11 [1,8,7,0,0,5,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step221871 : Forces 13 101 12 [1,8,7,0,0,5,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step315041 : Forces 13 101 13 [1,8,7,11,0,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315042 : Forces 13 101 13 [1,8,7,11,12,5,0,3,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step315043 : Forces 13 101 13 [1,8,7,11,0,5,12,3,10,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step315044 : Forces 13 101 13 [1,8,7,11,0,5,0,3,10,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step221872 : Forces 13 101 12 [1,8,7,11,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step315041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315042⟩, True.intro⟩, step315043⟩, True.intro⟩, True.intro⟩, step315044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221873 : Forces 13 101 12 [1,8,7,0,11,5,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step221874 : Forces 13 101 12 [1,8,7,0,0,5,11,3,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step221875 : Forces 13 101 12 [1,8,7,0,0,5,0,3,10,11,4,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step143840 : Forces 13 101 11 [1,8,7,0,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221872⟩, step221873⟩, True.intro⟩, step221874⟩, True.intro⟩, True.intro⟩, step221875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143841 : Forces 13 101 11 [1,8,7,0,0,5,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step83003 : Forces 13 101 10 [1,8,7,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143837⟩, step143838⟩, True.intro⟩, step143839⟩, True.intro⟩, step143840⟩, step143841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39843 : Forces 13 101 9 [1,8,7,0,0,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step83003
  decide +kernel

theorem step83004 : Forces 13 101 10 [1,0,7,8,0,5,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step221876 : Forces 13 101 12 [1,9,7,8,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221877 : Forces 13 101 12 [1,9,7,8,11,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step221878 : Forces 13 101 12 [1,9,7,8,0,5,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315045 : Forces 13 101 13 [1,9,7,8,0,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315046 : Forces 13 101 13 [1,9,7,8,12,5,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315047 : Forces 13 101 13 [1,9,7,8,0,5,12,3,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step315048 : Forces 13 101 13 [1,9,7,8,0,5,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221879 : Forces 13 101 12 [1,9,7,8,0,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step315045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315046⟩, True.intro⟩, step315047⟩, True.intro⟩, True.intro⟩, step315048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221880 : Forces 13 101 12 [1,9,7,8,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143842 : Forces 13 101 11 [1,9,7,8,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221877⟩, True.intro⟩, step221878⟩, True.intro⟩, step221879⟩, step221880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83005 : Forces 13 101 10 [1,9,7,8,0,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143842
  decide +kernel

theorem step83006 : Forces 13 101 10 [1,0,7,8,9,5,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step83007 : Forces 13 101 10 [1,0,7,8,0,5,9,3,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312626414820a31a3082),(416,p 0x653252812938d14a4122082),(417,p 0x32992940d14a40e1882),(417,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step143843 : Forces 13 101 11 [1,0,7,8,0,5,0,3,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step385346 : Forces 13 101 14 [1,10,7,8,0,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385347 : Forces 13 101 14 [1,10,7,8,13,5,0,3,9,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385348 : Forces 13 101 14 [1,10,7,8,0,5,13,3,9,0,4,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step385349 : Forces 13 101 14 [1,10,7,8,0,5,0,3,9,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step315049 : Forces 13 101 13 [1,10,7,8,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385347⟩, True.intro⟩, step385348⟩, True.intro⟩, True.intro⟩, step385349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221881 : Forces 13 101 12 [1,10,7,8,0,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315049
  decide +kernel

theorem step143844 : Forces 13 101 11 [1,10,7,8,0,5,0,3,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step221881
  decide +kernel

theorem step143845 : Forces 13 101 11 [1,0,7,8,10,5,0,3,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step143846 : Forces 13 101 11 [1,0,7,8,0,5,10,3,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step143847 : Forces 13 101 11 [1,0,7,8,0,5,0,3,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step83008 : Forces 13 101 10 [1,0,7,8,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step143843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143844⟩, True.intro⟩, True.intro⟩, step143845⟩, True.intro⟩, step143846⟩, True.intro⟩, True.intro⟩, step143847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83009 : Forces 13 101 10 [1,0,7,8,0,5,0,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step39844 : Forces 13 101 9 [1,0,7,8,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83005⟩, True.intro⟩, True.intro⟩, step83006⟩, True.intro⟩, step83007⟩, True.intro⟩, step83008⟩, step83009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83010 : Forces 13 101 10 [1,0,7,0,8,5,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step221882 : Forces 13 101 12 [1,9,7,0,8,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221883 : Forces 13 101 12 [1,9,7,11,8,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c8),(454,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step221884 : Forces 13 101 12 [1,9,7,0,8,5,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315050 : Forces 13 101 13 [1,9,7,0,8,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step315051 : Forces 13 101 13 [1,9,7,12,8,5,0,3,11,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step315052 : Forces 13 101 13 [1,9,7,0,8,5,12,3,11,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315053 : Forces 13 101 13 [1,9,7,0,8,5,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221885 : Forces 13 101 12 [1,9,7,0,8,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step315050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315051⟩, True.intro⟩, True.intro⟩, step315052⟩, True.intro⟩, True.intro⟩, step315053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221886 : Forces 13 101 12 [1,9,7,0,8,5,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143848 : Forces 13 101 11 [1,9,7,0,8,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221883⟩, True.intro⟩, True.intro⟩, step221884⟩, True.intro⟩, step221885⟩, step221886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83011 : Forces 13 101 10 [1,9,7,0,8,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143848
  decide +kernel

theorem step83012 : Forces 13 101 10 [1,0,7,9,8,5,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step83013 : Forces 13 101 10 [1,0,7,0,8,5,9,3,0,0,4,2] [] Required := by
  refine priced 10005 [(128,p 0x1964c4a0624e312614929120831a3082),(257,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step83014 : Forces 13 101 10 [1,0,7,0,8,5,0,3,9,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83015 : Forces 13 101 10 [1,0,7,0,8,5,0,3,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step39845 : Forces 13 101 9 [1,0,7,0,8,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83011⟩, True.intro⟩, step83012⟩, True.intro⟩, True.intro⟩, step83013⟩, True.intro⟩, step83014⟩, step83015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39846 : Forces 13 101 9 [1,0,7,0,0,5,8,3,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c5a4c4d120831a3082),(909,p 0xca64a5034910830e1882),(227,p 0xca64a502c910830e1882),(227,p 0xaa64a502c910830e1882)] ?_
  decide +kernel

theorem step83016 : Forces 13 101 10 [1,0,7,0,0,5,0,3,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step315054 : Forces 13 101 13 [1,9,7,0,0,5,0,3,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step385350 : Forces 13 101 14 [1,9,7,12,0,5,0,3,8,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422781 : Forces 13 101 15 [1,9,7,12,13,5,0,3,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422782 : Forces 13 101 15 [1,9,7,12,13,5,14,3,8,0,4,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step422783 : Forces 13 101 15 [1,9,7,12,13,5,0,3,8,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step385351 : Forces 13 101 14 [1,9,7,12,13,5,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step422781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422782⟩, True.intro⟩, True.intro⟩, step422783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385352 : Forces 13 101 14 [1,9,7,12,0,5,13,3,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step385353 : Forces 13 101 14 [1,9,7,12,0,5,0,3,8,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step315055 : Forces 13 101 13 [1,9,7,12,0,5,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step385350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385351⟩, True.intro⟩, step385352⟩, True.intro⟩, True.intro⟩, step385353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315056 : Forces 13 101 13 [1,9,7,0,12,5,0,3,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315057 : Forces 13 101 13 [1,9,7,0,0,5,12,3,8,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315058 : Forces 13 101 13 [1,9,7,0,0,5,0,3,8,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221887 : Forces 13 101 12 [1,9,7,0,0,5,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step315054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315055⟩, step315056⟩, True.intro⟩, step315057⟩, True.intro⟩, True.intro⟩, step315058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143849 : Forces 13 101 11 [1,9,7,0,0,5,0,3,8,0,4,2] [] Required := by
  refine advance 7 9 ?_ step221887
  decide +kernel

theorem step83017 : Forces 13 101 10 [1,9,7,0,0,5,0,3,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143849
  decide +kernel

theorem step83018 : Forces 13 101 10 [1,0,7,9,0,5,0,3,8,0,4,2] [] Required := by
  refine priced 10002 [(156,p 0x19314918a41524e62641481ca31a3082),(938,p 0x19314918a41324e622314818a3122082),(469,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step83019 : Forces 13 101 10 [1,0,7,0,9,5,0,3,8,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0x19314918a41524e612728d1883162882),(727,p 0x19314918a41324e612728d1883162882),(182,p 0x19314918a41324e612728d14830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step83020 : Forces 13 101 10 [1,0,7,0,0,5,9,3,8,0,4,2] [] Required := by
  refine priced 9997 [(769,p 0xc98a48c520628e4cf1883162882),(769,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step83021 : Forces 13 101 10 [1,0,7,0,0,5,0,3,8,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39847 : Forces 13 101 9 [1,0,7,0,0,5,0,3,8,0,4,2] [] Required := by
  refine splitGap ?_ step83016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83017⟩, True.intro⟩, step83018⟩, step83019⟩, True.intro⟩, step83020⟩, True.intro⟩, True.intro⟩, step83021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83022 : Forces 13 101 10 [1,0,7,0,0,5,0,3,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step221888 : Forces 13 101 12 [1,9,7,0,0,5,0,3,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step385354 : Forces 13 101 14 [1,9,7,11,0,5,0,3,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step385355 : Forces 13 101 14 [1,9,7,11,13,5,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step385356 : Forces 13 101 14 [1,9,7,11,0,5,13,3,0,8,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step385357 : Forces 13 101 14 [1,9,7,11,0,5,0,3,13,8,4,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step315059 : Forces 13 101 13 [1,9,7,11,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step385354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385355⟩, True.intro⟩, step385356⟩, True.intro⟩, step385357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221889 : Forces 13 101 12 [1,9,7,11,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step315059
  decide +kernel

theorem step221890 : Forces 13 101 12 [1,9,7,0,11,5,0,3,0,8,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step221891 : Forces 13 101 12 [1,9,7,0,0,5,11,3,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221892 : Forces 13 101 12 [1,9,7,0,0,5,0,3,11,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143850 : Forces 13 101 11 [1,9,7,0,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step221888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221889⟩, step221890⟩, True.intro⟩, step221891⟩, True.intro⟩, step221892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83023 : Forces 13 101 10 [1,9,7,0,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step143850
  decide +kernel

theorem step143851 : Forces 13 101 11 [1,0,7,9,0,5,0,3,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step385358 : Forces 13 101 14 [1,10,7,9,0,5,0,3,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step385359 : Forces 13 101 14 [1,10,7,9,13,5,0,3,0,8,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385360 : Forces 13 101 14 [1,10,7,9,0,5,13,3,0,8,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step385361 : Forces 13 101 14 [1,10,7,9,0,5,0,3,13,8,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step315060 : Forces 13 101 13 [1,10,7,9,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step385358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385359⟩, True.intro⟩, step385360⟩, True.intro⟩, step385361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221893 : Forces 13 101 12 [1,10,7,9,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step315060
  decide +kernel

theorem step143852 : Forces 13 101 11 [1,10,7,9,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step221893
  decide +kernel

theorem step143853 : Forces 13 101 11 [1,0,7,9,10,5,0,3,0,8,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143854 : Forces 13 101 11 [1,0,7,9,0,5,10,3,0,8,4,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a0624e29262241481ca3162882),(2,p 0x992940d14a40e1882),(1,p 0x264a5014a50e1882)] ?_
  decide +kernel

theorem step143855 : Forces 13 101 11 [1,0,7,9,0,5,0,3,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step83024 : Forces 13 101 10 [1,0,7,9,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step143851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143852⟩, True.intro⟩, True.intro⟩, step143853⟩, True.intro⟩, step143854⟩, True.intro⟩, step143855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83025 : Forces 13 101 10 [1,0,7,0,9,5,0,3,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step83026 : Forces 13 101 10 [1,0,7,0,0,5,9,3,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step83027 : Forces 13 101 10 [1,0,7,0,0,5,0,3,9,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39848 : Forces 13 101 9 [1,0,7,0,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step83022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83023⟩, True.intro⟩, step83024⟩, step83025⟩, True.intro⟩, step83026⟩, True.intro⟩, step83027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17974 : Forces 13 101 8 [1,0,7,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39843⟩, True.intro⟩, step39844⟩, step39845⟩, True.intro⟩, step39846⟩, True.intro⟩, step39847⟩, step39848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39849 : Forces 13 101 9 [1,0,0,7,0,5,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step143856 : Forces 13 101 11 [1,8,0,7,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221894 : Forces 13 101 12 [1,8,10,7,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221895 : Forces 13 101 12 [1,8,10,7,11,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step221896 : Forces 13 101 12 [1,8,10,7,0,5,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step315061 : Forces 13 101 13 [1,8,10,7,0,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315062 : Forces 13 101 13 [1,8,10,7,12,5,0,3,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step315063 : Forces 13 101 13 [1,8,10,7,0,5,12,3,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step315064 : Forces 13 101 13 [1,8,10,7,0,5,0,3,11,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221897 : Forces 13 101 12 [1,8,10,7,0,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step315061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315062⟩, True.intro⟩, step315063⟩, True.intro⟩, True.intro⟩, step315064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221898 : Forces 13 101 12 [1,8,10,7,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step143857 : Forces 13 101 11 [1,8,10,7,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221895⟩, True.intro⟩, step221896⟩, True.intro⟩, step221897⟩, step221898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221899 : Forces 13 101 12 [1,8,0,7,10,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221900 : Forces 13 101 12 [1,8,11,7,10,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c8),(454,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step221901 : Forces 13 101 12 [1,8,0,7,10,5,11,3,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x32c98940949c4a4c34518828c2),(278,p 0xca64a5024318818c2),(556,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step315065 : Forces 13 101 13 [1,8,0,7,10,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315066 : Forces 13 101 13 [1,8,12,7,10,5,0,3,11,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x64c524629054939849ca),(2,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step315067 : Forces 13 101 13 [1,8,0,7,10,5,12,3,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step315068 : Forces 13 101 13 [1,8,0,7,10,5,0,3,11,12,4,2] [] Required := by
  refine priced 8 [(1,p 0x4c939841ca34418820c2)] ?_
  decide +kernel

theorem step221902 : Forces 13 101 12 [1,8,0,7,10,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step315065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315067⟩, True.intro⟩, True.intro⟩, step315068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221903 : Forces 13 101 12 [1,8,0,7,10,5,0,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step143858 : Forces 13 101 11 [1,8,0,7,10,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221901⟩, True.intro⟩, step221902⟩, step221903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221904 : Forces 13 101 12 [1,8,0,7,0,5,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221905 : Forces 13 101 12 [1,8,11,7,0,5,10,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step221906 : Forces 13 101 12 [1,8,0,7,11,5,10,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step315069 : Forces 13 101 13 [1,8,0,7,0,5,10,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step447845 : Forces 13 101 17 [1,8,12,7,0,5,10,3,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step447846 : Forces 13 101 17 [1,8,12,7,16,5,10,3,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step447847 : Forces 13 101 17 [1,8,12,7,0,5,10,3,11,16,4,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step440489 : Forces 13 101 16 [1,8,12,7,0,5,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step447845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422784 : Forces 13 101 15 [1,8,12,7,0,5,10,3,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step440489
  decide +kernel

theorem step385362 : Forces 13 101 14 [1,8,12,7,0,5,10,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422784
  decide +kernel

theorem step315070 : Forces 13 101 13 [1,8,12,7,0,5,10,3,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step385362
  decide +kernel

theorem step315071 : Forces 13 101 13 [1,8,0,7,12,5,10,3,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step315072 : Forces 13 101 13 [1,8,0,7,0,5,10,3,11,12,4,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step221907 : Forces 13 101 12 [1,8,0,7,0,5,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step315069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315070⟩, True.intro⟩, step315071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221908 : Forces 13 101 12 [1,8,0,7,0,5,10,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step143859 : Forces 13 101 11 [1,8,0,7,0,5,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221905⟩, True.intro⟩, step221906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221907⟩, step221908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221909 : Forces 13 101 12 [1,8,0,7,0,5,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step315073 : Forces 13 101 13 [1,8,11,7,0,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315074 : Forces 13 101 13 [1,8,11,7,12,5,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step315075 : Forces 13 101 13 [1,8,11,7,0,5,12,3,10,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step315076 : Forces 13 101 13 [1,8,11,7,0,5,0,3,10,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step221910 : Forces 13 101 12 [1,8,11,7,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step315073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315074⟩, True.intro⟩, step315075⟩, True.intro⟩, True.intro⟩, step315076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315077 : Forces 13 101 13 [1,8,0,7,11,5,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315078 : Forces 13 101 13 [1,8,12,7,11,5,0,3,10,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step315079 : Forces 13 101 13 [1,8,0,7,11,5,12,3,10,0,4,2] [] Required := by
  refine priced 5001 [(213,p 0xc98a48c520528e34518828c2),(319,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step315080 : Forces 13 101 13 [1,8,0,7,11,5,0,3,10,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step221911 : Forces 13 101 12 [1,8,0,7,11,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step315077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315079⟩, True.intro⟩, True.intro⟩, step315080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315081 : Forces 13 101 13 [1,8,0,7,0,5,11,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315082 : Forces 13 101 13 [1,8,12,7,0,5,11,3,10,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step315083 : Forces 13 101 13 [1,8,0,7,12,5,11,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step315084 : Forces 13 101 13 [1,8,0,7,0,5,11,3,10,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step221912 : Forces 13 101 12 [1,8,0,7,0,5,11,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step315081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315082⟩, True.intro⟩, step315083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221913 : Forces 13 101 12 [1,8,0,7,0,5,0,3,10,11,4,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143860 : Forces 13 101 11 [1,8,0,7,0,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221910⟩, True.intro⟩, step221911⟩, True.intro⟩, step221912⟩, True.intro⟩, True.intro⟩, step221913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221914 : Forces 13 101 12 [1,8,0,7,0,5,0,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step315085 : Forces 13 101 13 [1,8,11,7,0,5,0,3,0,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step315086 : Forces 13 101 13 [1,8,11,7,12,5,0,3,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step315087 : Forces 13 101 13 [1,8,11,7,0,5,12,3,0,10,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step315088 : Forces 13 101 13 [1,8,11,7,0,5,0,3,12,10,4,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step221915 : Forces 13 101 12 [1,8,11,7,0,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step315085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315086⟩, True.intro⟩, step315087⟩, True.intro⟩, step315088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221916 : Forces 13 101 12 [1,8,0,7,11,5,0,3,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step221917 : Forces 13 101 12 [1,8,0,7,0,5,11,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step221918 : Forces 13 101 12 [1,8,0,7,0,5,0,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143861 : Forces 13 101 11 [1,8,0,7,0,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221915⟩, True.intro⟩, step221916⟩, True.intro⟩, step221917⟩, True.intro⟩, step221918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83028 : Forces 13 101 10 [1,8,0,7,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143857⟩, True.intro⟩, step143858⟩, True.intro⟩, step143859⟩, True.intro⟩, step143860⟩, step143861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39850 : Forces 13 101 9 [1,8,0,7,0,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step83028
  decide +kernel

theorem step83029 : Forces 13 101 10 [1,0,8,7,0,5,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step221919 : Forces 13 101 12 [1,9,8,7,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221920 : Forces 13 101 12 [1,9,8,7,11,5,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step221921 : Forces 13 101 12 [1,9,8,7,0,5,11,3,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step315089 : Forces 13 101 13 [1,9,8,7,0,5,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step315090 : Forces 13 101 13 [1,9,8,7,12,5,0,3,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step315091 : Forces 13 101 13 [1,9,8,7,0,5,12,3,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step315092 : Forces 13 101 13 [1,9,8,7,0,5,0,3,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221922 : Forces 13 101 12 [1,9,8,7,0,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step315089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315090⟩, True.intro⟩, step315091⟩, True.intro⟩, True.intro⟩, step315092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221923 : Forces 13 101 12 [1,9,8,7,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143862 : Forces 13 101 11 [1,9,8,7,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221920⟩, True.intro⟩, step221921⟩, True.intro⟩, step221922⟩, step221923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83030 : Forces 13 101 10 [1,9,8,7,0,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143862
  decide +kernel

theorem step83031 : Forces 13 101 10 [1,0,8,7,9,5,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step143863 : Forces 13 101 11 [1,0,8,7,0,5,9,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step143864 : Forces 13 101 11 [1,10,8,7,0,5,9,3,0,0,4,2] [] Required := by
  refine priced 10 [(2,p 0xca64a5025271a2948),(1,p 0x194c94a0314a),(1,p 0x154c94a0314a)] ?_
  decide +kernel

theorem step143865 : Forces 13 101 11 [1,0,8,7,10,5,9,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step143866 : Forces 13 101 11 [1,0,8,7,0,5,9,3,10,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a48c520628e314626414820a3162882),(2333,p 0xa1082)] ?_
  decide +kernel

theorem step143867 : Forces 13 101 11 [1,0,8,7,0,5,9,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step83032 : Forces 13 101 10 [1,0,8,7,0,5,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143864⟩, True.intro⟩, True.intro⟩, step143865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143866⟩, step143867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143868 : Forces 13 101 11 [1,0,8,7,0,5,0,3,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step385363 : Forces 13 101 14 [1,10,8,7,0,5,0,3,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385364 : Forces 13 101 14 [1,10,8,7,13,5,0,3,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step385365 : Forces 13 101 14 [1,10,8,7,0,5,13,3,9,0,4,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step385366 : Forces 13 101 14 [1,10,8,7,0,5,0,3,9,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step315093 : Forces 13 101 13 [1,10,8,7,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step385363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385364⟩, True.intro⟩, step385365⟩, True.intro⟩, True.intro⟩, step385366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221924 : Forces 13 101 12 [1,10,8,7,0,5,0,3,9,0,4,2] [] Required := by
  refine advance 7 9 ?_ step315093
  decide +kernel

theorem step143869 : Forces 13 101 11 [1,10,8,7,0,5,0,3,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step221924
  decide +kernel

theorem step143870 : Forces 13 101 11 [1,0,8,7,10,5,0,3,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step143871 : Forces 13 101 11 [1,0,8,7,0,5,10,3,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step143872 : Forces 13 101 11 [1,0,8,7,0,5,0,3,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step83033 : Forces 13 101 10 [1,0,8,7,0,5,0,3,9,0,4,2] [] Required := by
  refine splitGap ?_ step143868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143869⟩, True.intro⟩, True.intro⟩, step143870⟩, True.intro⟩, step143871⟩, True.intro⟩, True.intro⟩, step143872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83034 : Forces 13 101 10 [1,0,8,7,0,5,0,3,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step39851 : Forces 13 101 9 [1,0,8,7,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83030⟩, True.intro⟩, True.intro⟩, step83031⟩, True.intro⟩, step83032⟩, True.intro⟩, step83033⟩, step83034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39852 : Forces 13 101 9 [1,0,0,7,8,5,0,3,0,0,4,2] [] Required := by
  refine priced 42 [(1,p 0x32c98941524e610728839069a3082),(2,p 0x32c98941524e61072883906962882),(1,p 0x32c98941320e61072883906962882)] ?_
  decide +kernel

theorem step83035 : Forces 13 101 10 [1,0,0,7,0,5,8,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step315094 : Forces 13 101 13 [1,9,0,7,0,5,8,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step422785 : Forces 13 101 15 [1,9,12,7,0,5,8,3,0,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step422786 : Forces 13 101 15 [1,9,12,7,14,5,8,3,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step440490 : Forces 13 101 16 [1,9,12,7,0,5,8,3,14,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440491 : Forces 13 101 16 [1,9,12,7,15,5,8,3,14,0,4,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step440492 : Forces 13 101 16 [1,9,12,7,0,5,8,3,14,15,4,2] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step422787 : Forces 13 101 15 [1,9,12,7,0,5,8,3,14,0,4,2] [] Required := by
  refine splitGap ?_ step440490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422788 : Forces 13 101 15 [1,9,12,7,0,5,8,3,0,14,4,2] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step385367 : Forces 13 101 14 [1,9,12,7,0,5,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step422785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422787⟩, step422788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315095 : Forces 13 101 13 [1,9,12,7,0,5,8,3,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step385367
  decide +kernel

theorem step315096 : Forces 13 101 13 [1,9,0,7,12,5,8,3,0,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98940a49c4a4c34518828c2),(417,p 0xca64a5024318818c2)] ?_
  decide +kernel

theorem step315097 : Forces 13 101 13 [1,9,0,7,0,5,8,3,12,0,4,2] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c520628e314626494844618830c2),(667,p 0x64c524629029472241482c418820c2),(2222,p 0x18c6)] ?_
  decide +kernel

theorem step315098 : Forces 13 101 13 [1,9,0,7,0,5,8,3,0,12,4,2] [] Required := by
  refine collision 5 8 9 11 16 ?_
  decide +kernel

theorem step221925 : Forces 13 101 12 [1,9,0,7,0,5,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315095⟩, True.intro⟩, step315096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315097⟩, step315098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143873 : Forces 13 101 11 [1,9,0,7,0,5,8,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step221925
  decide +kernel

theorem step83036 : Forces 13 101 10 [1,9,0,7,0,5,8,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143873
  decide +kernel

theorem step83037 : Forces 13 101 10 [1,0,9,7,0,5,8,3,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 16 ?_
  decide +kernel

theorem step83038 : Forces 13 101 10 [1,0,0,7,9,5,8,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 16 ?_
  decide +kernel

theorem step83039 : Forces 13 101 10 [1,0,0,7,0,5,8,3,9,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x19314918a40c51c628c4c929089e3882),(417,p 0x19314918a40c51c528c4c82907962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step83040 : Forces 13 101 10 [1,0,0,7,0,5,8,3,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step39853 : Forces 13 101 9 [1,0,0,7,0,5,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83036⟩, step83037⟩, True.intro⟩, step83038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83039⟩, step83040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39854 : Forces 13 101 9 [1,0,0,7,0,5,0,3,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step83041 : Forces 13 101 10 [1,0,0,7,0,5,0,3,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step221926 : Forces 13 101 12 [1,9,0,7,0,5,0,3,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385368 : Forces 13 101 14 [1,9,11,7,0,5,0,3,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step385369 : Forces 13 101 14 [1,9,11,7,13,5,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step385370 : Forces 13 101 14 [1,9,11,7,0,5,13,3,0,8,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step385371 : Forces 13 101 14 [1,9,11,7,0,5,0,3,13,8,4,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step315099 : Forces 13 101 13 [1,9,11,7,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step385368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385369⟩, True.intro⟩, step385370⟩, True.intro⟩, step385371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221927 : Forces 13 101 12 [1,9,11,7,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step315099
  decide +kernel

theorem step385372 : Forces 13 101 14 [1,9,0,7,11,5,0,3,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step385373 : Forces 13 101 14 [1,9,13,7,11,5,0,3,0,8,4,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step385374 : Forces 13 101 14 [1,9,0,7,11,5,13,3,0,8,4,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step385375 : Forces 13 101 14 [1,9,0,7,11,5,0,3,13,8,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step315100 : Forces 13 101 13 [1,9,0,7,11,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step385372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385374⟩, True.intro⟩, step385375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221928 : Forces 13 101 12 [1,9,0,7,11,5,0,3,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step315100
  decide +kernel

theorem step221929 : Forces 13 101 12 [1,9,0,7,0,5,11,3,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step221930 : Forces 13 101 12 [1,9,0,7,0,5,0,3,11,8,4,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step143874 : Forces 13 101 11 [1,9,0,7,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step221926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221927⟩, True.intro⟩, step221928⟩, True.intro⟩, step221929⟩, True.intro⟩, step221930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83042 : Forces 13 101 10 [1,9,0,7,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step143874
  decide +kernel

theorem step143875 : Forces 13 101 11 [1,0,9,7,0,5,0,3,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step385376 : Forces 13 101 14 [1,10,9,7,0,5,0,3,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step385377 : Forces 13 101 14 [1,10,9,7,13,5,0,3,0,8,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step385378 : Forces 13 101 14 [1,10,9,7,0,5,13,3,0,8,4,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step385379 : Forces 13 101 14 [1,10,9,7,0,5,0,3,13,8,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step315101 : Forces 13 101 13 [1,10,9,7,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step385376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385377⟩, True.intro⟩, step385378⟩, True.intro⟩, step385379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221931 : Forces 13 101 12 [1,10,9,7,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step315101
  decide +kernel

theorem step143876 : Forces 13 101 11 [1,10,9,7,0,5,0,3,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step221931
  decide +kernel

theorem step143877 : Forces 13 101 11 [1,0,9,7,10,5,0,3,0,8,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143878 : Forces 13 101 11 [1,0,9,7,0,5,10,3,0,8,4,2] [] Required := by
  refine priced 3335 [(139,p 0x64c4a0624e312626414820a31a3082),(972,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step143879 : Forces 13 101 11 [1,0,9,7,0,5,0,3,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step83043 : Forces 13 101 10 [1,0,9,7,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step143875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143876⟩, True.intro⟩, True.intro⟩, step143877⟩, True.intro⟩, step143878⟩, True.intro⟩, step143879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83044 : Forces 13 101 10 [1,0,0,7,9,5,0,3,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step83045 : Forces 13 101 10 [1,0,0,7,0,5,9,3,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step83046 : Forces 13 101 10 [1,0,0,7,0,5,0,3,9,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step39855 : Forces 13 101 9 [1,0,0,7,0,5,0,3,0,8,4,2] [] Required := by
  refine splitGap ?_ step83041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83042⟩, step83043⟩, True.intro⟩, step83044⟩, True.intro⟩, step83045⟩, True.intro⟩, step83046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17975 : Forces 13 101 8 [1,0,0,7,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39850⟩, step39851⟩, True.intro⟩, step39852⟩, True.intro⟩, step39853⟩, True.intro⟩, step39854⟩, step39855⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
