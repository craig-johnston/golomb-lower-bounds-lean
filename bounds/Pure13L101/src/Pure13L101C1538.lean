import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41959 : Forces 13 101 9 [1,0,4,7,0,0,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step41960 : Forces 13 101 9 [1,8,4,7,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step41961 : Forces 13 101 9 [1,0,4,7,8,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step86707 : Forces 13 101 10 [1,0,4,7,0,8,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step86708 : Forces 13 101 10 [1,9,4,7,0,8,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step86709 : Forces 13 101 10 [1,0,4,7,9,8,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step148159 : Forces 13 101 11 [1,0,4,7,0,8,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148160 : Forces 13 101 11 [1,10,4,7,0,8,9,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148161 : Forces 13 101 11 [1,0,4,7,10,8,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step318884 : Forces 13 101 13 [1,0,4,7,0,8,9,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318885 : Forces 13 101 13 [1,12,4,7,0,8,9,6,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step318886 : Forces 13 101 13 [1,0,4,7,12,8,9,6,10,0,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step318887 : Forces 13 101 13 [1,0,4,7,0,8,9,6,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225946 : Forces 13 101 12 [1,0,4,7,0,8,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step318884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318885⟩, True.intro⟩, True.intro⟩, step318886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148162 : Forces 13 101 11 [1,0,4,7,0,8,9,6,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225946
  decide +kernel

theorem step148163 : Forces 13 101 11 [1,0,4,7,0,8,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86710 : Forces 13 101 10 [1,0,4,7,0,8,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148160⟩, True.intro⟩, True.intro⟩, step148161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148162⟩, step148163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148164 : Forces 13 101 11 [1,0,4,7,0,8,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148165 : Forces 13 101 11 [1,10,4,7,0,8,0,6,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148166 : Forces 13 101 11 [1,0,4,7,10,8,0,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step318888 : Forces 13 101 13 [1,0,4,7,0,8,10,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318889 : Forces 13 101 13 [1,12,4,7,0,8,10,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step318890 : Forces 13 101 13 [1,0,4,7,12,8,10,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step318891 : Forces 13 101 13 [1,0,4,7,0,8,10,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step225947 : Forces 13 101 12 [1,0,4,7,0,8,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step318888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318889⟩, True.intro⟩, True.intro⟩, step318890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148167 : Forces 13 101 11 [1,0,4,7,0,8,10,6,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225947
  decide +kernel

theorem step148168 : Forces 13 101 11 [1,0,4,7,0,8,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86711 : Forces 13 101 10 [1,0,4,7,0,8,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step148164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148165⟩, True.intro⟩, True.intro⟩, step148166⟩, True.intro⟩, step148167⟩, True.intro⟩, True.intro⟩, step148168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148169 : Forces 13 101 11 [1,0,4,7,0,8,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step148170 : Forces 13 101 11 [1,10,4,7,0,8,0,6,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step148171 : Forces 13 101 11 [1,0,4,7,10,8,0,6,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step387754 : Forces 13 101 14 [1,0,4,7,0,8,10,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387755 : Forces 13 101 14 [1,13,4,7,0,8,10,6,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step387756 : Forces 13 101 14 [1,0,4,7,13,8,10,6,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step387757 : Forces 13 101 14 [1,0,4,7,0,8,10,6,13,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step318892 : Forces 13 101 13 [1,0,4,7,0,8,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step387754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387755⟩, True.intro⟩, True.intro⟩, step387756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225948 : Forces 13 101 12 [1,0,4,7,0,8,10,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step318892
  decide +kernel

theorem step148172 : Forces 13 101 11 [1,0,4,7,0,8,10,6,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step225948
  decide +kernel

theorem step148173 : Forces 13 101 11 [1,0,4,7,0,8,0,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step86712 : Forces 13 101 10 [1,0,4,7,0,8,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step148169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148170⟩, True.intro⟩, True.intro⟩, step148171⟩, True.intro⟩, step148172⟩, True.intro⟩, step148173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41962 : Forces 13 101 9 [1,0,4,7,0,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86708⟩, True.intro⟩, True.intro⟩, step86709⟩, True.intro⟩, step86710⟩, True.intro⟩, step86711⟩, step86712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86713 : Forces 13 101 10 [1,0,4,7,0,0,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step86714 : Forces 13 101 10 [1,9,4,7,0,0,8,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step86715 : Forces 13 101 10 [1,0,4,7,9,0,8,6,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step148174 : Forces 13 101 11 [1,0,4,7,0,9,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148175 : Forces 13 101 11 [1,10,4,7,0,9,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148176 : Forces 13 101 11 [1,0,4,7,10,9,8,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step318893 : Forces 13 101 13 [1,0,4,7,0,9,8,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318894 : Forces 13 101 13 [1,12,4,7,0,9,8,6,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step318895 : Forces 13 101 13 [1,0,4,7,12,9,8,6,10,0,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step318896 : Forces 13 101 13 [1,0,4,7,0,9,8,6,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225949 : Forces 13 101 12 [1,0,4,7,0,9,8,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step318893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318894⟩, True.intro⟩, True.intro⟩, step318895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148177 : Forces 13 101 11 [1,0,4,7,0,9,8,6,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225949
  decide +kernel

theorem step318897 : Forces 13 101 13 [1,0,4,7,0,9,8,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step318898 : Forces 13 101 13 [1,12,4,7,0,9,8,6,0,10,3,2] [] Required := by
  refine collision 0 2 9 11 13 ?_
  decide +kernel

theorem step318899 : Forces 13 101 13 [1,0,4,7,12,9,8,6,0,10,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step318900 : Forces 13 101 13 [1,0,4,7,0,9,8,6,12,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step225950 : Forces 13 101 12 [1,0,4,7,0,9,8,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step318897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318898⟩, True.intro⟩, True.intro⟩, step318899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148178 : Forces 13 101 11 [1,0,4,7,0,9,8,6,0,10,3,2] [] Required := by
  refine advance 2 4 ?_ step225950
  decide +kernel

theorem step86716 : Forces 13 101 10 [1,0,4,7,0,9,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148175⟩, True.intro⟩, True.intro⟩, step148176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148177⟩, step148178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148179 : Forces 13 101 11 [1,0,4,7,0,0,8,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148180 : Forces 13 101 11 [1,10,4,7,0,0,8,6,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148181 : Forces 13 101 11 [1,0,4,7,10,0,8,6,9,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step318901 : Forces 13 101 13 [1,0,4,7,0,10,8,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318902 : Forces 13 101 13 [1,12,4,7,0,10,8,6,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step318903 : Forces 13 101 13 [1,0,4,7,12,10,8,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step318904 : Forces 13 101 13 [1,0,4,7,0,10,8,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step225951 : Forces 13 101 12 [1,0,4,7,0,10,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step318901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318902⟩, True.intro⟩, True.intro⟩, step318903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148182 : Forces 13 101 11 [1,0,4,7,0,10,8,6,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225951
  decide +kernel

theorem step148183 : Forces 13 101 11 [1,0,4,7,0,0,8,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86717 : Forces 13 101 10 [1,0,4,7,0,0,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step148179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148180⟩, True.intro⟩, True.intro⟩, step148181⟩, step148182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86718 : Forces 13 101 10 [1,0,4,7,0,0,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41963 : Forces 13 101 9 [1,0,4,7,0,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86714⟩, True.intro⟩, True.intro⟩, step86715⟩, step86716⟩, True.intro⟩, True.intro⟩, step86717⟩, step86718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86719 : Forces 13 101 10 [1,0,4,7,0,0,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step86720 : Forces 13 101 10 [1,9,4,7,0,0,0,6,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step86721 : Forces 13 101 10 [1,0,4,7,9,0,0,6,8,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step148184 : Forces 13 101 11 [1,0,4,7,0,9,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148185 : Forces 13 101 11 [1,10,4,7,0,9,0,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148186 : Forces 13 101 11 [1,0,4,7,10,9,0,6,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step318905 : Forces 13 101 13 [1,0,4,7,0,9,10,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318906 : Forces 13 101 13 [1,12,4,7,0,9,10,6,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step318907 : Forces 13 101 13 [1,0,4,7,12,9,10,6,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step318908 : Forces 13 101 13 [1,0,4,7,0,9,10,6,8,12,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step225952 : Forces 13 101 12 [1,0,4,7,0,9,10,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step318905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318906⟩, True.intro⟩, True.intro⟩, step318907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148187 : Forces 13 101 11 [1,0,4,7,0,9,10,6,8,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225952
  decide +kernel

theorem step148188 : Forces 13 101 11 [1,0,4,7,0,9,0,6,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step86722 : Forces 13 101 10 [1,0,4,7,0,9,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148185⟩, True.intro⟩, True.intro⟩, step148186⟩, True.intro⟩, step148187⟩, True.intro⟩, True.intro⟩, step148188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148189 : Forces 13 101 11 [1,0,4,7,0,0,9,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148190 : Forces 13 101 11 [1,10,4,7,0,0,9,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148191 : Forces 13 101 11 [1,0,4,7,10,0,9,6,8,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step318909 : Forces 13 101 13 [1,0,4,7,0,10,9,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318910 : Forces 13 101 13 [1,12,4,7,0,10,9,6,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step318911 : Forces 13 101 13 [1,0,4,7,12,10,9,6,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step318912 : Forces 13 101 13 [1,0,4,7,0,10,9,6,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step225953 : Forces 13 101 12 [1,0,4,7,0,10,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step318909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318910⟩, True.intro⟩, True.intro⟩, step318911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148192 : Forces 13 101 11 [1,0,4,7,0,10,9,6,8,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225953
  decide +kernel

theorem step148193 : Forces 13 101 11 [1,0,4,7,0,0,9,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86723 : Forces 13 101 10 [1,0,4,7,0,0,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148190⟩, True.intro⟩, True.intro⟩, step148191⟩, step148192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86724 : Forces 13 101 10 [1,0,4,7,0,0,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step41964 : Forces 13 101 9 [1,0,4,7,0,0,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step86719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86720⟩, True.intro⟩, True.intro⟩, step86721⟩, step86722⟩, step86723⟩, True.intro⟩, True.intro⟩, step86724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41965 : Forces 13 101 9 [1,0,4,7,0,0,0,6,0,8,3,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step19051 : Forces 13 101 8 [1,0,4,7,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step41959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41960⟩, True.intro⟩, True.intro⟩, step41961⟩, step41962⟩, step41963⟩, True.intro⟩, step41964⟩, step41965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41966 : Forces 13 101 9 [1,0,4,0,7,0,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step148194 : Forces 13 101 11 [1,8,4,0,7,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step148195 : Forces 13 101 11 [1,8,4,10,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step225954 : Forces 13 101 12 [1,8,4,0,7,10,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step225955 : Forces 13 101 12 [1,8,4,11,7,10,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step225956 : Forces 13 101 12 [1,8,4,0,7,10,11,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step225957 : Forces 13 101 12 [1,8,4,0,7,10,0,6,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step225958 : Forces 13 101 12 [1,8,4,0,7,10,0,6,0,11,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x264a5020e7122106),(3334,p 0x12948739c2108)] ?_
  decide +kernel

theorem step148196 : Forces 13 101 11 [1,8,4,0,7,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step225954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225955⟩, True.intro⟩, True.intro⟩, step225956⟩, True.intro⟩, step225957⟩, step225958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225959 : Forces 13 101 12 [1,8,4,0,7,0,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step225960 : Forces 13 101 12 [1,8,4,11,7,0,10,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step424618 : Forces 13 101 15 [1,8,4,0,7,11,10,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step424619 : Forces 13 101 15 [1,8,4,14,7,11,10,6,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step441557 : Forces 13 101 16 [1,8,4,0,7,11,10,6,14,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441558 : Forces 13 101 16 [1,8,4,15,7,11,10,6,14,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step441559 : Forces 13 101 16 [1,8,4,0,7,11,10,6,14,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step424620 : Forces 13 101 15 [1,8,4,0,7,11,10,6,14,0,3,2] [] Required := by
  refine splitGap ?_ step441557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424621 : Forces 13 101 15 [1,8,4,0,7,11,10,6,0,14,3,2] [] Required := by
  refine priced 2 [(1,p 0x132528122106)] ?_
  decide +kernel

theorem step387758 : Forces 13 101 14 [1,8,4,0,7,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step424618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424620⟩, step424621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318913 : Forces 13 101 13 [1,8,4,0,7,11,10,6,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387758
  decide +kernel

theorem step225961 : Forces 13 101 12 [1,8,4,0,7,11,10,6,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318913
  decide +kernel

theorem step424622 : Forces 13 101 15 [1,8,4,0,7,0,10,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424623 : Forces 13 101 15 [1,8,4,14,7,0,10,6,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step441560 : Forces 13 101 16 [1,8,4,0,7,14,10,6,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441561 : Forces 13 101 16 [1,8,4,15,7,14,10,6,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step441562 : Forces 13 101 16 [1,8,4,0,7,14,10,6,11,15,3,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step424624 : Forces 13 101 15 [1,8,4,0,7,14,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step441560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424625 : Forces 13 101 15 [1,8,4,0,7,0,10,6,11,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387759 : Forces 13 101 14 [1,8,4,0,7,0,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step424622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424623⟩, True.intro⟩, step424624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318914 : Forces 13 101 13 [1,8,4,0,7,0,10,6,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387759
  decide +kernel

theorem step225962 : Forces 13 101 12 [1,8,4,0,7,0,10,6,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318914
  decide +kernel

theorem step225963 : Forces 13 101 12 [1,8,4,0,7,0,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148197 : Forces 13 101 11 [1,8,4,0,7,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step225959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225960⟩, True.intro⟩, step225961⟩, True.intro⟩, True.intro⟩, step225962⟩, step225963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225964 : Forces 13 101 12 [1,8,4,0,7,0,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step225965 : Forces 13 101 12 [1,8,4,11,7,0,0,6,10,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step424626 : Forces 13 101 15 [1,8,4,0,7,11,0,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424627 : Forces 13 101 15 [1,8,4,14,7,11,0,6,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step441563 : Forces 13 101 16 [1,8,4,0,7,11,14,6,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450315 : Forces 13 101 18 [1,8,4,15,7,11,14,6,10,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450316 : Forces 13 101 18 [1,8,4,15,7,11,14,6,10,17,3,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step448385 : Forces 13 101 17 [1,8,4,15,7,11,14,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step450315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441564 : Forces 13 101 16 [1,8,4,15,7,11,14,6,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448385
  decide +kernel

theorem step441565 : Forces 13 101 16 [1,8,4,0,7,11,14,6,10,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step424628 : Forces 13 101 15 [1,8,4,0,7,11,14,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step441563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424629 : Forces 13 101 15 [1,8,4,0,7,11,0,6,10,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step387760 : Forces 13 101 14 [1,8,4,0,7,11,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step424626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424627⟩, True.intro⟩, True.intro⟩, step424628⟩, True.intro⟩, True.intro⟩, step424629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318915 : Forces 13 101 13 [1,8,4,0,7,11,0,6,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387760
  decide +kernel

theorem step225966 : Forces 13 101 12 [1,8,4,0,7,11,0,6,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318915
  decide +kernel

theorem step424630 : Forces 13 101 15 [1,8,4,0,7,0,11,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424631 : Forces 13 101 15 [1,8,4,14,7,0,11,6,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step441566 : Forces 13 101 16 [1,8,4,0,7,14,11,6,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441567 : Forces 13 101 16 [1,8,4,15,7,14,11,6,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step441568 : Forces 13 101 16 [1,8,4,0,7,14,11,6,10,15,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step424632 : Forces 13 101 15 [1,8,4,0,7,14,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step441566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424633 : Forces 13 101 15 [1,8,4,0,7,0,11,6,10,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387761 : Forces 13 101 14 [1,8,4,0,7,0,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step424630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424631⟩, True.intro⟩, step424632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318916 : Forces 13 101 13 [1,8,4,0,7,0,11,6,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387761
  decide +kernel

theorem step225967 : Forces 13 101 12 [1,8,4,0,7,0,11,6,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318916
  decide +kernel

theorem step225968 : Forces 13 101 12 [1,8,4,0,7,0,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148198 : Forces 13 101 11 [1,8,4,0,7,0,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step225964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225965⟩, True.intro⟩, step225966⟩, step225967⟩, True.intro⟩, True.intro⟩, step225968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148199 : Forces 13 101 11 [1,8,4,0,7,0,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86725 : Forces 13 101 10 [1,8,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148195⟩, True.intro⟩, step148196⟩, step148197⟩, True.intro⟩, step148198⟩, step148199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41967 : Forces 13 101 9 [1,8,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86725
  decide +kernel

theorem step41968 : Forces 13 101 9 [1,0,4,8,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step86726 : Forces 13 101 10 [1,0,4,0,7,8,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step225969 : Forces 13 101 12 [1,9,4,0,7,8,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step225970 : Forces 13 101 12 [1,9,4,11,7,8,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step318917 : Forces 13 101 13 [1,9,4,0,7,8,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step318918 : Forces 13 101 13 [1,9,4,12,7,8,11,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step448386 : Forces 13 101 17 [1,9,4,0,7,8,11,6,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448387 : Forces 13 101 17 [1,9,4,16,7,8,11,6,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step448388 : Forces 13 101 17 [1,9,4,0,7,8,11,6,12,16,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step441569 : Forces 13 101 16 [1,9,4,0,7,8,11,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step448386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424634 : Forces 13 101 15 [1,9,4,0,7,8,11,6,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441569
  decide +kernel

theorem step387762 : Forces 13 101 14 [1,9,4,0,7,8,11,6,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424634
  decide +kernel

theorem step318919 : Forces 13 101 13 [1,9,4,0,7,8,11,6,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387762
  decide +kernel

theorem step318920 : Forces 13 101 13 [1,9,4,0,7,8,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225971 : Forces 13 101 12 [1,9,4,0,7,8,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step318917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318919⟩, step318920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318921 : Forces 13 101 13 [1,9,4,0,7,8,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318922 : Forces 13 101 13 [1,9,4,12,7,8,0,6,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448389 : Forces 13 101 17 [1,9,4,0,7,8,12,6,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448390 : Forces 13 101 17 [1,9,4,16,7,8,12,6,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step448391 : Forces 13 101 17 [1,9,4,0,7,8,12,6,11,16,3,2] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step441570 : Forces 13 101 16 [1,9,4,0,7,8,12,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step448389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424635 : Forces 13 101 15 [1,9,4,0,7,8,12,6,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441570
  decide +kernel

theorem step387763 : Forces 13 101 14 [1,9,4,0,7,8,12,6,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424635
  decide +kernel

theorem step318923 : Forces 13 101 13 [1,9,4,0,7,8,12,6,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387763
  decide +kernel

theorem step318924 : Forces 13 101 13 [1,9,4,0,7,8,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225972 : Forces 13 101 12 [1,9,4,0,7,8,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step318921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318922⟩, True.intro⟩, True.intro⟩, step318923⟩, True.intro⟩, True.intro⟩, step318924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225973 : Forces 13 101 12 [1,9,4,0,7,8,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148200 : Forces 13 101 11 [1,9,4,0,7,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step225969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225970⟩, True.intro⟩, True.intro⟩, step225971⟩, True.intro⟩, step225972⟩, step225973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86727 : Forces 13 101 10 [1,9,4,0,7,8,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148200
  decide +kernel

theorem step86728 : Forces 13 101 10 [1,0,4,9,7,8,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step86729 : Forces 13 101 10 [1,0,4,0,7,8,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step86730 : Forces 13 101 10 [1,0,4,0,7,8,0,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step148201 : Forces 13 101 11 [1,0,4,0,7,8,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step148202 : Forces 13 101 11 [1,10,4,0,7,8,0,6,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step148203 : Forces 13 101 11 [1,0,4,10,7,8,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step225974 : Forces 13 101 12 [1,0,4,0,7,8,10,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225975 : Forces 13 101 12 [1,11,4,0,7,8,10,6,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225976 : Forces 13 101 12 [1,0,4,11,7,8,10,6,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step225977 : Forces 13 101 12 [1,0,4,0,7,8,10,6,11,9,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step148204 : Forces 13 101 11 [1,0,4,0,7,8,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step225974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225975⟩, True.intro⟩, step225976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148205 : Forces 13 101 11 [1,0,4,0,7,8,0,6,10,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86731 : Forces 13 101 10 [1,0,4,0,7,8,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step148201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148202⟩, True.intro⟩, step148203⟩, True.intro⟩, True.intro⟩, step148204⟩, True.intro⟩, step148205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41969 : Forces 13 101 9 [1,0,4,0,7,8,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86727⟩, True.intro⟩, step86728⟩, True.intro⟩, True.intro⟩, step86729⟩, True.intro⟩, step86730⟩, step86731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86732 : Forces 13 101 10 [1,0,4,0,7,0,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step86733 : Forces 13 101 10 [1,9,4,0,7,0,8,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step86734 : Forces 13 101 10 [1,0,4,9,7,0,8,6,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0524e448314398818c3162882),(416,p 0x1964b4a04a4e448314398818c3162882),(417,p 0xcb24a50252722398a18c4162882)] ?_
  decide +kernel

theorem step148206 : Forces 13 101 11 [1,0,4,0,7,9,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step148207 : Forces 13 101 11 [1,10,4,0,7,9,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148208 : Forces 13 101 11 [1,0,4,10,7,9,8,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step148209 : Forces 13 101 11 [1,0,4,0,7,9,8,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step225978 : Forces 13 101 12 [1,0,4,0,7,9,8,6,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225979 : Forces 13 101 12 [1,11,4,0,7,9,8,6,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step225980 : Forces 13 101 12 [1,0,4,11,7,9,8,6,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step225981 : Forces 13 101 12 [1,0,4,0,7,9,8,6,11,10,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step148210 : Forces 13 101 11 [1,0,4,0,7,9,8,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step225978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225979⟩, True.intro⟩, step225980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86735 : Forces 13 101 10 [1,0,4,0,7,9,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148207⟩, True.intro⟩, step148208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148209⟩, step148210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148211 : Forces 13 101 11 [1,0,4,0,7,0,8,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148212 : Forces 13 101 11 [1,10,4,0,7,0,8,6,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148213 : Forces 13 101 11 [1,0,4,10,7,0,8,6,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step225982 : Forces 13 101 12 [1,0,4,0,7,10,8,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225983 : Forces 13 101 12 [1,11,4,0,7,10,8,6,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step225984 : Forces 13 101 12 [1,0,4,11,7,10,8,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step225985 : Forces 13 101 12 [1,0,4,0,7,10,8,6,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step148214 : Forces 13 101 11 [1,0,4,0,7,10,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step225982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225983⟩, True.intro⟩, step225984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148215 : Forces 13 101 11 [1,0,4,0,7,0,8,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86736 : Forces 13 101 10 [1,0,4,0,7,0,8,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step148211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148212⟩, True.intro⟩, step148213⟩, True.intro⟩, step148214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86737 : Forces 13 101 10 [1,0,4,0,7,0,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41970 : Forces 13 101 9 [1,0,4,0,7,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86733⟩, True.intro⟩, step86734⟩, True.intro⟩, step86735⟩, True.intro⟩, True.intro⟩, step86736⟩, step86737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86738 : Forces 13 101 10 [1,0,4,0,7,0,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step86739 : Forces 13 101 10 [1,9,4,0,7,0,0,6,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step86740 : Forces 13 101 10 [1,0,4,9,7,0,0,6,8,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step148216 : Forces 13 101 11 [1,0,4,0,7,9,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step148217 : Forces 13 101 11 [1,10,4,0,7,9,0,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148218 : Forces 13 101 11 [1,0,4,10,7,9,0,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step148219 : Forces 13 101 11 [1,0,4,0,7,9,10,6,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148220 : Forces 13 101 11 [1,0,4,0,7,9,0,6,8,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86741 : Forces 13 101 10 [1,0,4,0,7,9,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148217⟩, True.intro⟩, step148218⟩, True.intro⟩, True.intro⟩, step148219⟩, True.intro⟩, True.intro⟩, step148220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148221 : Forces 13 101 11 [1,0,4,0,7,0,9,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148222 : Forces 13 101 11 [1,10,4,0,7,0,9,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148223 : Forces 13 101 11 [1,0,4,10,7,0,9,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step225986 : Forces 13 101 12 [1,0,4,0,7,10,9,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225987 : Forces 13 101 12 [1,11,4,0,7,10,9,6,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step225988 : Forces 13 101 12 [1,0,4,11,7,10,9,6,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step225989 : Forces 13 101 12 [1,0,4,0,7,10,9,6,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step148224 : Forces 13 101 11 [1,0,4,0,7,10,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step225986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225987⟩, True.intro⟩, step225988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148225 : Forces 13 101 11 [1,0,4,0,7,0,9,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86742 : Forces 13 101 10 [1,0,4,0,7,0,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148222⟩, True.intro⟩, step148223⟩, True.intro⟩, step148224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86743 : Forces 13 101 10 [1,0,4,0,7,0,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step41971 : Forces 13 101 9 [1,0,4,0,7,0,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step86738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86739⟩, True.intro⟩, step86740⟩, True.intro⟩, step86741⟩, step86742⟩, True.intro⟩, True.intro⟩, step86743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86744 : Forces 13 101 10 [1,0,4,0,7,0,0,6,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step86745 : Forces 13 101 10 [1,9,4,0,7,0,0,6,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step86746 : Forces 13 101 10 [1,0,4,9,7,0,0,6,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step148226 : Forces 13 101 11 [1,0,4,0,7,9,0,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step148227 : Forces 13 101 11 [1,10,4,0,7,9,0,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step148228 : Forces 13 101 11 [1,0,4,10,7,9,0,6,0,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step148229 : Forces 13 101 11 [1,0,4,0,7,9,10,6,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148230 : Forces 13 101 11 [1,0,4,0,7,9,0,6,10,8,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step86747 : Forces 13 101 10 [1,0,4,0,7,9,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step148226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148227⟩, True.intro⟩, step148228⟩, True.intro⟩, True.intro⟩, step148229⟩, True.intro⟩, step148230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148231 : Forces 13 101 11 [1,0,4,0,7,0,9,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step148232 : Forces 13 101 11 [1,10,4,0,7,0,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step148233 : Forces 13 101 11 [1,0,4,10,7,0,9,6,0,8,3,2] [] Required := by
  refine priced 10000 [(221,p 0x64c4a0624e44831441881cc3162882),(441,p 0x64c4a0524e44831441881cc3162882),(220,p 0x64c4a0524e448314398818c3162882),(736,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step318925 : Forces 13 101 13 [1,0,4,0,7,10,9,6,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step318926 : Forces 13 101 13 [1,12,4,0,7,10,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step318927 : Forces 13 101 13 [1,0,4,12,7,10,9,6,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step318928 : Forces 13 101 13 [1,0,4,0,7,10,9,6,12,8,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step225990 : Forces 13 101 12 [1,0,4,0,7,10,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step318925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318926⟩, True.intro⟩, step318927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148234 : Forces 13 101 11 [1,0,4,0,7,10,9,6,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step225990
  decide +kernel

theorem step148235 : Forces 13 101 11 [1,0,4,0,7,0,9,6,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86748 : Forces 13 101 10 [1,0,4,0,7,0,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step148231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148232⟩, True.intro⟩, step148233⟩, True.intro⟩, step148234⟩, True.intro⟩, True.intro⟩, step148235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86749 : Forces 13 101 10 [1,0,4,0,7,0,0,6,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step41972 : Forces 13 101 9 [1,0,4,0,7,0,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step86744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86745⟩, True.intro⟩, step86746⟩, True.intro⟩, step86747⟩, step86748⟩, True.intro⟩, step86749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19052 : Forces 13 101 8 [1,0,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step41966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41967⟩, True.intro⟩, step41968⟩, True.intro⟩, step41969⟩, step41970⟩, True.intro⟩, step41971⟩, step41972⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
